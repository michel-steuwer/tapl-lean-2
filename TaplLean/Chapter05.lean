-- Chapter 5: Untyped Lambda-Calculus (Named Variables)

import TaplLean.Finset

namespace Chapter05

-- Syntax of Terms (Figure 5-3)
inductive Term where
  | var : String → Term
  | abs : String → Term → Term
  | app : Term → Term → Term
  deriving Repr

def Term.toString : Term → String
  | .var x => x
  | .abs x t => "(λ" ++ x ++ ". " ++ Term.toString t ++ ")"
  | .app t1 t2 => "(" ++ Term.toString t1 ++ " " ++ Term.toString t2 ++ ")"

instance : ToString Term := ⟨Term.toString⟩

def isVal : Term → Bool
  | .abs _ _ => true
  | _ => false

-- Free variables (Def 5.3.2)
def fv : Term → Finset String
  | .var x => [x]
  | .abs x t1 => (fv t1) \ [x]
  | .app t1 t2 => (fv t1) ∪ (fv t2)

-- Pick a fresh name not in `used`
partial def pickFresh (x : String) (used : Finset String) : String :=
  if x ∈ used then pickFresh (x ++ "'") used else x

-- Capture-avoiding substitution (Def 5.3.5): [x ↦ s]t
partial def subst (x : String) (s : Term) : Term → Term
  | .var y =>
    if y == x then
      s
    else
      .var y
  | .abs y t1 =>
    if y == x then
      .abs y t1
    else if y ∉ (fv s) then
      .abs y (subst x s t1)
    else
      let y' := pickFresh y (insert x (fv s ∪ fv t1))
      .abs y' (subst x s (subst y (.var y') t1))
  | .app t1 t2 => .app (subst x s t1) (subst x s t2)

-- Substitution notation: ["x" |-> s] t  ≈  [x ↦ s]t in the book
scoped notation:75 "[" x " |-> " s "]" t => subst x s t

abbrev Error α := Except String α

mutual

def e_app1 (t1 t2 : Term) : Error Term := do
  let t1' ← eval1 t1
  return .app t1' t2
termination_by (sizeOf t1, 1)

def e_app2 (v1 : {v1 : Term // isVal v1}) (t2 : Term) : Error Term := do
  let t2' ← eval1 t2
  return .app v1.val t2'
termination_by (sizeOf t2, 1)

def e_appabs (x : String) (t12 : Term) (v2 : {v2 : Term // isVal v2}) : Error Term := do
  return [x |-> v2.val]t12

-- Single-step call-by-value evaluation (Figure 5-3)
def eval1 (t : Term) : Error Term :=
  match t with
  | .app (.abs x t12) t2 =>
      if h : isVal t2 then
        e_appabs x t12 ⟨t2, h⟩
      else
        e_app2 ⟨.abs x t12, rfl⟩ t2
  | .app t1 t2 => e_app1 t1 t2
  | .abs _ _ => .ok t
  | _ => .error s!"term `{t}' is stuck"
termination_by (sizeOf t, 0)

end

partial
def eval (t : Term) : Error Term := do
    let t' <- eval1 t
    if isVal t' then
      .ok t'
    else
      eval t'

-- Syntax category mirroring TAPL Figure 5-3, usable via untyped[…]
declare_syntax_cat untypedTerm

syntax:1024 ident                         : untypedTerm  -- variable
syntax:1024 "(" untypedTerm ")"           : untypedTerm  -- parentheses
syntax:10   "λ" ident "." untypedTerm     : untypedTerm  -- abstraction
syntax:50   untypedTerm:50 untypedTerm:51 : untypedTerm  -- application (left-assoc)
syntax:1024 "{" ident "}"                 : untypedTerm  -- splice a Lean-defined Identifier
syntax:1024 "{" term "}"                  : untypedTerm  -- splice a Lean-defined Term

syntax "untyped[" untypedTerm "]" : term

macro_rules
  | `(untyped[ $x:ident ]) =>
      `(Term.var $(Lean.Syntax.mkStrLit x.getId.toString))
  | `(untyped[ ( $t ) ]) =>
      `(untyped[ $t ])
  | `(untyped[ λ $x:ident . $t ]) =>
      `(Term.abs $(Lean.Syntax.mkStrLit x.getId.toString) (untyped[ $t ]))
  | `(untyped[ $t1 $t2 ]) =>
      `(Term.app (untyped[ $t1 ]) (untyped[ $t2 ]))
  | `(untyped[ {$x:ident} ]) => `($x)
  | `(untyped[ {$x:term} ]) => `($x)

-- Tests
namespace Examples

macro "#show" t:term : command => `(#eval IO.println $t)

def id := untyped[λx. x]
#show eval untyped[{id} ({id} (λz. {id} z))]

def tru  := untyped[λt. λf. t]
def fls  := untyped[λt. λf. f]
def test := untyped[λl. λm. λ n. l m n]
#show eval untyped[{test} {tru} v w]
#show eval1 untyped[{test} {tru} v w]
#show (eval1 untyped[{test} {tru} v w]) >>= eval1
#show (eval1 untyped[{test} {tru} v w]) >>= eval1 >>= eval1
#show (eval1 untyped[{test} {tru} v w]) >>= eval1 >>= eval1 >>= eval1
#show (eval1 untyped[{test} {tru} v w]) >>= eval1 >>= eval1 >>= eval1 >>= eval1

def and := untyped[λb. λc. b c {fls}]
#show eval untyped[{and} {tru} {tru}]
#show eval untyped[{and} {tru} {fls}]

def pair := untyped[λf. λs. λb. b f s]
def fst  := untyped[λp. p {tru}]
def snd  := untyped[λp. p {fls}]
#show eval untyped[{fst} ({pair} v w)]

def c (n : Nat) : Term :=
  let rec f := fun (i: Nat) (c: Term -> Term) => match i with
    | 0 => c (.var "z")
    | i + 1 => f i (fun v => c (.app (.var "s") v))
  let body : Term := f n (fun x => x)
  untyped[λs. λz. {body}]
#show c 0
#show c 1
#show c 2
#show c 3

def scc := untyped[λn. λs. λz. s (n s z)]
#show eval untyped[{scc} {c 0}]

def plus  := untyped[λm. λn. λs. λz. m s (n s z)]
def times := untyped[λm. λn. m ({plus} n) {c 0}]

def iszro := untyped[λm. m (λx. {fls}) {tru}]
#show eval untyped[{iszro} {c 1}]
#show eval untyped[{iszro} ({times} {c 0} {c 2})]

def zz := untyped[{pair} {c 0} {c 0}]
def ss := untyped[λp. {pair} ({snd} p) ({plus} {c 1} ({snd} p))]
def prd := untyped[λm. {fst} (m {ss} {zz})]

def sub : Term := untyped[λm. λn. n {prd} m]

def equal : Term := untyped[λm. λn. {and} ({iszro} ({sub} m n)) ({iszro} ({sub} n m))]

#show eval untyped[{equal} {c 3} {c 3}]

def omega := untyped[(λx. x x) (λx. x x)]
def fix := untyped[λf. (λx. f (λy. x x y)) (λx. f (λy. x x y))]

def g := untyped[λfct. λn.
  ({equal} n {c 0})
    {c 1}
    ({times} n (fct ({prd} n)))]
def factorial := untyped[{fix} {g}]

end Examples

end Chapter05
