-- Chapter 6: Untyped Lambda-Calculus (De Bruijn Indices)
-- TAPL Chapter 6, call-by-value evaluation

namespace Chapter06

inductive Term where
  | var : Nat → Term
  | abs : Term → Term
  | app : Term → Term → Term
  deriving Repr

def isVal : Term → Bool
  | .abs _ => true
  | _ => false

-- Shift all free variables ≥ c by d (Definition 6.2.1)
def termShift (d : Int) (c : Nat) : Term → Term
  | .var k => if k >= c then .var ((k : Int) + d).toNat else .var k
  | .abs t1 => .abs (termShift d (c + 1) t1)
  | .app t1 t2 => .app (termShift d c t1) (termShift d c t2)

-- Substitution (Definition 6.2.4): [j ↦ s]t
def termSubst (j : Nat) (s : Term) : Term → Term
  | .var k => if k == j then s else .var k
  | .abs t1 => .abs (termSubst (j + 1) (termShift 1 0 s) t1)
  | .app t1 t2 => .app (termSubst j s t1) (termSubst j s t2)

-- Beta reduction: substitute s for the top variable and shift down
def termSubstTop (s : Term) (t : Term) : Term :=
  termShift (-1) 0 (termSubst 0 (termShift 1 0 s) t)

-- Single-step call-by-value evaluation
def eval1 : Term → Option Term
  | .app (.abs t12) v2 =>
    if isVal v2 then some (termSubstTop v2 t12)  -- E-AppAbs
    else eval1 v2 >>= fun v2' => some (.app (.abs t12) v2')  -- E-App2
  | .app t1 t2 =>
    if isVal t1 then
      eval1 t2 >>= fun t2' => some (.app t1 t2')  -- E-App2
    else
      eval1 t1 >>= fun t1' => some (.app t1' t2)  -- E-App1
  | _ => none

-- Multi-step evaluation
partial def eval (t : Term) : Term :=
  match eval1 t with
  | some t' => eval t'
  | none => t

end Chapter06

-- Tests
namespace Chapter06.Examples

def idTerm    : Term := .abs (.var 0)
def constTerm : Term := .abs (.abs (.var 1))
def tru       : Term := .abs (.abs (.var 1))  -- λ.λ. 1  (select first)
def fls       : Term := .abs (.abs (.var 0))  -- λ.λ. 0  (select second)

#eval eval (.app idTerm idTerm)       -- expected: abs (var 0)
#eval termShift 2 0 (.var 0)         -- expected: var 2  (free var shifted)
#eval termShift 2 0 (.abs (.var 0))  -- expected: abs (var 0) (bound var, not shifted)

end Chapter06.Examples
