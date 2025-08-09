module MinHS.Evaluator where

import qualified MinHS.Env as E
import MinHS.Syntax
import MinHS.Pretty
import qualified Prettyprinter as PP
import Prettyprinter.Render.Terminal (AnsiStyle)
import Debug.Trace
import Text.Show.Functions ()

type VEnv = E.Env Value
data Value = I Integer
           | B Bool
           | Nil
           | Cons Integer Value
           | Closure VEnv Exp
           | Partial Exp
           | IsClos {fname::String, bvar::String, env::VEnv, form::Exp}
           | NClos {fname::String, bvars::[String], env::VEnv, form::Exp}
           | PartialPrim Op [Value]
           | Thunk (VEnv -> Value) -- for lazy lists
           deriving (Show)

prettyValue :: Value -> PP.Doc AnsiStyle
prettyValue (I i) = numeric i
prettyValue (B b) = datacon (show b)
prettyValue Nil = datacon "Nil"
prettyValue (Cons x v) = PP.parens (datacon "Cons" PP.<+> numeric x PP.<+> prettyValue v)


data MachineState = MachineState
  { msEnv :: VEnv
  , msExp :: Exp
  , msStack :: [Value]
  , environment :: VEnv
  }

-- do not change this definition
evaluate :: Program -> Value
evaluate [Bind _ _ _ e] = evalE e -- this is the original definition
evaluate _ = error "Input program did not have exactly one binding"

-- do not change this definition
evalE :: Exp -> Value
evalE expr = loop (msInitialState expr)
  where 
    loop ms = --(trace "debug message") $  -- uncomment this line and pretty print the machine state/parts of it to
                                        -- observe the machine states
             if (msInFinalState newMsState)
                then msGetValue newMsState
                else loop newMsState
              where
                 newMsState = msStep ms

msInitialState :: Exp -> MachineState
msInitialState expr = MachineState
  { msEnv = E.empty
  , msExp = expr
  , msStack = []
  , environment = E.empty
  }

-- checks whether machine is in final state
msInFinalState :: MachineState -> Bool
msInFinalState ms = case msExp ms of
  (Num _) -> null (msStack ms)
  (Con _) -> null (msStack ms)
  (App _ _) -> null (msStack ms)
  _ -> False

-- returns the final value if machine is in final state. If the machine is not in final state, throw an error
msGetValue :: MachineState -> Value
msGetValue ms = myEval (msEnv ms) (msExp ms)

msStep :: MachineState -> MachineState
msStep ms =
  case msExp ms of
    exp -> 
      -- Evaluating using myEval
      let val = myEval (msEnv ms) exp
      in case val of
        I n -> ms { msExp = Num n, msStack = [] } 
        B b -> ms { msExp = Con (show b), msStack = [] }
        Nil -> ms { msExp = Con "Nil", msStack = [] }
        Cons n v -> ms { msExp = App (App (Con "Cons") (Num n)) (valueToExp v), msStack = [] }  -- Handle non-empty list constructor
        IsClos {fname = funcname, env = fenv, form = e1, bvar = para} ->
          error "Closure values are not directly executable in this context."
        _ -> error "Expected an integer result from expression evaluation"

valueToExp :: Value -> Exp
valueToExp (I n) = Num n
valueToExp (B b) = Con (if b then "True" else "False")
valueToExp Nil = Con "Nil"
valueToExp (Cons n v) = App (App (Con "Cons") (Num n)) (valueToExp v)
valueToExp (Closure env exp) = exp 

myEval :: VEnv -> Exp -> Value
myEval g (Con str) = case str of 
        "True" -> B True
        "False"-> B False
        "Nil"->Nil
        _-> error "unimplemented"

myEval g (Num i) = I i
myEval g (Con "Nil") = Nil

myEval g (Letrec binds body) =
  let recEnv = foldl (\env (Bind name _ _ exp) -> E.add env (name, Thunk (\env' -> myEval env' exp))) g binds
      recEnv' = foldr (\(Bind name _ _ _) env -> E.add env (name, Thunk (\env' -> myEval env' (Var name)))) recEnv binds
  in myEval recEnv' body


myEval g (Var id) =
  case E.lookup g id of
    Just (Thunk thunk) -> thunk g  -- Force the evaluation of the thunk
    Just val -> val
    Nothing -> error $ "Variable not found: " ++ id


myEval g (App (App (Con "Cons") x) xs) =
  case (myEval g x, myEval g xs) of
    (I n, v) -> Cons n v
    _ -> error "Invalid Cons application"

myEval g (App (Prim Null) xs) = case myEval g xs of
  Nil -> B True
  Cons _ _ -> B False
  Thunk thunk -> case thunk g of  -- Force the thunk and then apply Null
    Nil -> B True
    Cons _ _ -> B False
    _ -> error "Invalid Null application"
  _ -> error "Invalid Null application"

myEval g (App (Prim Head) xs) = case myEval g xs of
  Cons n _ -> I n
  Thunk thunk -> case thunk g of
    Cons n _ -> I n
    _ -> error "Invalid Head application"
  _ -> error "Invalid Head application"

myEval g (App (Prim Tail) xs) = case myEval g xs of
  Cons _ v -> v
  Thunk thunk -> case thunk g of  -- Force the thunk and then apply Tail
    Cons _ v -> v
    _ -> error "Invalid Tail application"
  _ -> error "Invalid Tail application"

myEval g (App (App (Prim op) (Num x)) (Num y)) = case op of
        Add->I (x + y)
        Sub->I (x - y)
        Mul->I (x * y)
        Quot->I (quot x y)
        Gt->B (x > y)
        Lt->B (x < y)
        Eq->B (x == y)
        Ne->if (y == 0) then
                error "divide by 0 error"
            else
                B (x /= y)
        Ge->B (x >= y)
        Le->B (x <= y)

myEval g (App (App (Prim op) (Num x)) e) = 
        myEval g (App (App (Prim op) (Num x)) (Num y))
                where (I y) = myEval g e

myEval g (App (App (Prim op) e1) e2) = 
        myEval g (App (App (Prim op) (Num x)) e2)
                where (I x) = myEval g e1

myEval g (App (Prim op) (Num x)) = case op of
        Neg -> I ((-1) * x)
        Add -> PartialPrim Add [I x] -- Partial application of addition
        Sub -> PartialPrim Sub [I x] -- Partial application of subtraction
        Mul -> PartialPrim Mul [I x] -- Partial application of multiplication
        --  other operations
        _   -> error "partial apps not implemented"

myEval g (If (e1) (e2) (e3)) = case myEval g e1 of
        B True->myEval g e2
        B False->myEval g e3

myEval g (Let bindings body) =
  let newEnv = foldl addBinding g bindings
  in myEval newEnv body

myEval g (Recfun (Bind funcname ftype [para] e1)) =
          IsClos {fname = funcname, env = g, form = e1, bvar = para}        

myEval g (Recfun (Bind funcname ftype params e1)) =
  NClos {fname = funcname, env = g, form = e1, bvars = params}

myEval g (App e1 e2) =
  let e1' = myEval g e1
      e2' = myEval g e2
  in case e1' of
       IsClos {} -> applyFunc g e1' e2'
       NClos {} -> applyNClos g e1' e2'
       PartialPrim op args -> applyPrim op (args ++ [e2'])
       _ -> error $ "Cannot apply non-functional value: " ++ show e1'


-- Function to apply a primitive operation to its arguments
applyPrim :: Op -> [Value] -> Value
applyPrim op args = case (op, args) of
  (Neg, [I x]) -> I (-x)
  (Add, [I x, I y]) -> I (x + y)
  (Sub, [I x, I y]) -> I (x - y)
  (Mul, [I x, I y]) -> I (x * y)
  (Quot, [I x, I y]) -> if y == 0 then error "divide by 0 error" else I (quot x y)
  (Gt, [I x, I y]) -> B (x > y)
  (Lt, [I x, I y]) -> B (x < y)
  (Eq, [I x, I y]) -> B (x == y)
  (Ne, [I x, I y]) -> B (x /= y)
  (Ge, [I x, I y]) -> B (x >= y)
  (Le, [I x, I y]) -> B (x <= y)
  _ -> error "Primitive operation applied with incorrect number of arguments"

applyFunc :: VEnv -> Value -> Value -> Value
applyFunc g (IsClos {bvar = boundvar, env = fenv, form = fform, fname = name}) val =
    let fc = IsClos {bvar = boundvar, env = fenv, form = fform, fname = name}
    in myEval (E.addAll fenv [(boundvar, val),(name,fc)]) fform
applyFunc g clos@(Closure {}) val =
  let envWithSelf = E.add g (fname clos, clos)
  in myEval envWithSelf (form clos)

applyNClos :: VEnv -> Value -> Value -> Value
applyNClos g (NClos {bvars = [], env = fenv, form = fform, fname = name}) val =
  error "No parameters left"
applyNClos g (NClos {bvars = [param], env = fenv, form = fform, fname = name}) val =
  myEval (E.add fenv (param, val)) fform
applyNClos g (NClos {bvars = (param:remainingParams), env = fenv, form = fform, fname = name}) val =
  let newEnv = E.add fenv (param, val)
  in NClos { bvars = remainingParams, env = newEnv, form = fform, fname = name }

addBinding :: VEnv -> Bind -> VEnv
addBinding env (Bind bound _ [] exp) = E.add env (bound, myEval env exp)
addBinding env (Bind bound _ params exp) =
  let closure = Closure env (foldr (\param body -> App (Con "Lambda") (Var param)) exp params)
  in E.add env (bound, closure)
