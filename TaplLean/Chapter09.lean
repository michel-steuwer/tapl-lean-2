-- Chapter 5: Untyped Lambda-Calculus (Named Variables)

import TaplLean.Finset

namespace Chapter09

-- Syntax of Terms and Types (Figure 9-1)
mutual

inductive Term where
  | var : String → Term
  | abs : String → Typ → Term → Term
  | app : Term → Term → Term
  deriving Repr

inductive Typ where
  | base : String → Typ
  | fn : Typ → Typ → Typ
  deriving Repr, BEq

end

def Typ.toString : Typ → String
  | .base s => s
  | .fn t1 t2 => s!"{t1.toString} -> {t2.toString}"

instance : ToString Typ := ⟨Typ.toString⟩

def Term.toString : Term → String
  | .var x => x
  | .abs x T t => "(λ" ++ x ++ ":" ++ T.toString ++ ". " ++ t.toString ++ ")"
  | .app t1 t2 => "(" ++ t1.toString ++ " " ++ t2.toString ++ ")"

instance : ToString Term := ⟨Term.toString⟩

def isVal : Term → Bool
  | .abs _ _ _ => true
  | _ => false

-- Free variables (Def 5.3.2)
def fv : Term → Finset String
  | .var x => [x]
  | .abs x _ t1 => (fv t1) \ [x]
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
  | .abs y T t1 =>
    if y == x then
      .abs y T t1
    else if y ∉ (fv s) then
      .abs y T (subst x s t1)
    else
      let y' := pickFresh y (insert x (fv s ∪ fv t1))
      .abs y' T (subst x s (subst y (.var y') t1))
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
  | .app (.abs x T11 t12) t2 =>
      if h : isVal t2 then
        e_appabs x t12 ⟨t2, h⟩
      else
        e_app2 ⟨.abs x T11 t12, rfl⟩ t2
  | .app t1 t2 => e_app1 t1 t2
  | .abs _ _ _ => .ok t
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

abbrev Context := List (String × Typ)

def assertEq (t1: Typ) (t2: Typ) : Error Unit :=
  if t1 == t2 then .ok () else throw s!"{t1} != {t2}"

mutual

partial def t_var (Γ : Context) (x : String) : Error Typ := do
  match Γ.lookup x with
    | .some T => return T
    | .none => throw s!"T-Var rule failed: `{x}' is not in the context `{Γ}'"

partial def t_abs (Γ : Context) (x : String) (T1 : Typ) (t2 : Term) : Error Typ := do
  let T2 <- check (Γ.insert (x, T1)) t2
  return .fn T1 T2

partial def t_app (Γ : Context) (t1 : Term) (t2 : Term) : Error Typ := do
  let T11_to_T12 <- check Γ t1
  match T11_to_T12 with
    | .fn T11 T12 =>
      let T11' <- check Γ t2
      (assertEq T11 T11').mapError (s!"T-App rule failed: types are not equal: " ++ ·)
      return T12
    | _ => throw s!"T-App rule failed: type of `{t1}' is not a function type: `{T11_to_T12}'"

partial def check (Γ : Context) (t : Term) : Error Typ :=
  match t with
    | .var x => t_var Γ x
    | .abs x T1 t2 => t_abs Γ x T1 t2
    | .app t1 t2 => t_app Γ t1 t2

end

scoped notation:50 Γ " ⊢ " t => check Γ t

-- Syntax category mirroring TAPL Figure 5-3, usable via typed[…]
declare_syntax_cat typedTerm
declare_syntax_cat typedTypes

syntax:1024 ident                                   : typedTerm  -- variable
syntax:1024 "(" typedTerm ")"                       : typedTerm  -- parentheses
syntax:10   "λ" ident ":" typedTypes "." typedTerm  : typedTerm  -- abstraction
syntax:50   typedTerm:50 typedTerm:51               : typedTerm  -- application (left-assoc)
syntax:1024 "{" ident "}"                           : typedTerm  -- splice a Lean-defined Identifier
syntax:1024 "{" term "}"                            : typedTerm  -- splice a Lean-defined Term

syntax:1024 ident                 : typedTypes -- base
syntax:50 typedTypes:51 "->" typedTypes:50  : typedTypes -- function (righ-assoc)

syntax "typed[" typedTerm "]" : term
syntax "type[" typedTypes "]" : term

macro_rules
  | `(typed[ $x:ident ]) =>
      `(Term.var $(Lean.Syntax.mkStrLit x.getId.toString))
  | `(typed[ ( $t ) ]) =>
      `(typed[ $t ])
  | `(typed[ λ $x:ident : $T:typedTypes . $t ]) =>
      `(Term.abs $(Lean.Syntax.mkStrLit x.getId.toString) (type[ $T ]) (typed[ $t ]))
  | `(typed[ $t1 $t2 ]) =>
      `(Term.app (typed[ $t1 ]) (typed[ $t2 ]))
  | `(typed[ {$x:ident} ]) => `($x)
  | `(typed[ {$x:term} ]) => `($x)

macro_rules
  | `(type[ $x:ident ]) =>
      `(Typ.base $(Lean.Syntax.mkStrLit x.getId.toString))
  | `(type[ $T1 -> $T2 ]) =>
      `(Typ.fn (type[ $T1 ]) (type[ $T2 ]))

-- macro "check[" ctx:term "⊢" t:typedTerm "]" : term => `(check $ctx typed[$t])

-- Tests
namespace Examples

macro "#show" t:term : command => `(#eval IO.println $t)

def id := typed[λx:Bool. x]
#show eval typed[{id} ({id} (λz:Bool. {id} z))]

#show check [("true", type[Bool])] typed[(λx:Bool. x) true]

end Examples

end Chapter09
