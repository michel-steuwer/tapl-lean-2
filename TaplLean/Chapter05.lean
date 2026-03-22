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

abbrev Error α := Except String α

mutual

def e_app1 (t1 t2 : Term) : Error Term := do
  let t1' ← eval t1
  return .app t1' t2
termination_by (sizeOf t1, 1)

def e_app2 (v1 : {v1 : Term // isVal v1}) (t2 : Term) : Error Term := do
  let t2' ← eval t2
  return .app v1.val t2'
termination_by (sizeOf t2, 1)

def e_appabs (x : String) (t12 : Term) (v2 : {v2 : Term // isVal v2}) : Error Term :=
  .ok (subst x v2.val t12)

-- Single-step call-by-value evaluation (Figure 5-3)
def eval (t : Term) : Error Term :=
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
def eval! (t : Term) : String :=
  match eval t with
    | .ok t' =>
      if isVal t' then
        t'.toString 
      else eval! t'
    | .error m => m

-- Syntax category mirroring TAPL Figure 5-3, usable via tapl[…]
declare_syntax_cat taplTerm

syntax:1024 ident                     : taplTerm  -- variable
syntax:1024 "(" taplTerm ")"          : taplTerm  -- parentheses
syntax:1024 "#" ident                 : taplTerm  -- splice a Lean-defined Term
syntax:10   "λ" ident "." taplTerm    : taplTerm  -- abstraction
syntax:50   taplTerm:50 taplTerm:51   : taplTerm  -- application (left-assoc)

syntax "tapl[" taplTerm "]" : term

macro_rules
  | `(tapl[ #$x:ident ]) => `($x)
  | `(tapl[ $x:ident ]) =>
      `(Term.var $(Lean.Syntax.mkStrLit x.getId.toString))
  | `(tapl[ λ $x:ident . $t ]) =>
      `(Term.abs $(Lean.Syntax.mkStrLit x.getId.toString) (tapl[ $t ]))
  | `(tapl[ $t1 $t2 ]) =>
      `(Term.app (tapl[ $t1 ]) (tapl[ $t2 ]))
  | `(tapl[ ( $t ) ]) =>
      `(tapl[ $t ])

-- Substitution notation: ["x" |-> s] t  ≈  [x ↦ s]t in the book
scoped notation:75 "[" x " |-> " s "]" t => subst x s t

-- Tests
namespace Examples

def idTerm : Term := tapl[λx. x]
def tru    : Term := tapl[λt. λf. t]
def fls    : Term := tapl[λt. λf. f]
def test   : Term := tapl[λl. λm. λ n. l m n]
#eval eval! tapl[#test #tru v w]

def and    : Term := tapl[λb. λc. b c #fls]
#eval eval! tapl[#and #tru #tru]
#eval eval! tapl[#and #tru #fls]

def pair   : Term := tapl[λf. λs. λb. b f s]
def fst    : Term := tapl[λp. p #tru]
def snd    : Term := tapl[λp. p #fls]
#eval eval! tapl[#fst (#pair v w)]

#eval eval! tapl[(λx. x) (λx. x)]
#eval (["x" |-> tapl[y]] tapl[λy. x]).toString

end Examples

end Chapter05
