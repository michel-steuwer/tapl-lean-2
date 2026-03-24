-- Chapter 6: Untyped Lambda-Calculus (De Bruijn Indices)
-- TAPL Chapter 6, call-by-value evaluation

namespace Chapter06

inductive Term where
  | var : Nat → Term
  | abs : Term → Term
  | app : Term → Term → Term
  deriving Repr

def Term.toString : Term → String
  | .var k     => s!"{k}"
  | .abs t     => "(λ. " ++ Term.toString t ++ ")"
  | .app t1 t2 => "(" ++ Term.toString t1 ++ " " ++ Term.toString t2 ++ ")"

instance : ToString Term := ⟨Term.toString⟩

def isVal : Term → Bool
  | .abs _ => true
  | _ => false

-- Shift all free variables ≥ c by d (Definition 6.2.1)
def shift (d : Int) (c : Nat) : Term → Term
  | .var k     => if k >= c then .var ((k : Int) + d).toNat else .var k
  | .abs t1    => .abs (shift d (c + 1) t1)
  | .app t1 t2 => .app (shift d c t1) (shift d c t2)

-- Substitution (Definition 6.2.4): [j ↦ s]t
def subst (j : Nat) (s : Term) : Term → Term
  | .var k     => if k == j then s else .var k
  | .abs t1    => .abs (subst (j + 1) (shift 1 0 s) t1)
  | .app t1 t2 => .app (subst j s t1) (subst j s t2)

-- Substitution notation: [n |-> s] t  ≈  [n ↦ s]t in the book
scoped notation:75 "[" n " |-> " s "]" t => subst n s t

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

def e_appabs (t12 : Term) (v2 : {v2 : Term // isVal v2}) : Error Term := do
  return shift (-1) 0 ([0 |-> (shift 1 0 v2.val)]t12)

-- Single-step call-by-value evaluation (Figure 5-3)
def eval1 (t : Term) : Error Term :=
  match t with
    | .app (.abs t12) t2 =>
      if h : isVal t2 then
        e_appabs t12 ⟨t2, h⟩
      else
        e_app2 ⟨.abs t12, rfl⟩ t2
    | .app t1 t2 => e_app1 t1 t2
    | .abs t => .ok (.abs t)
    | t => .error s!"term `{t}' is stuck"
termination_by (sizeOf t, 0)

end

-- Multi-step evaluation
partial def eval (t : Term) : Error Term := do
  let t' ← eval1 t
  if isVal t' then .ok t' else eval t'

-- Syntax category for De Bruijn lambda terms, usable via db[…]
declare_syntax_cat dbTerm

syntax:1024 num                  : dbTerm  -- variable (De Bruijn index)
syntax:1024 "(" dbTerm ")"       : dbTerm  -- parentheses
syntax:1024 "{" term "}"         : dbTerm  -- splice a Lean-defined Term
syntax:10   "λ" "." dbTerm       : dbTerm  -- abstraction
syntax:50   dbTerm:50 dbTerm:51  : dbTerm  -- application (left-assoc)

syntax "db[" dbTerm "]" : term

macro_rules
  | `(db[ $n:num ])      => `(Term.var $n)
  | `(db[ ($t) ])        => `(db[ $t ])
  | `(db[ λ . $t ])      => `(Term.abs (db[ $t ]))
  | `(db[ $t1 $t2 ])     => `(Term.app (db[ $t1 ]) (db[ $t2 ]))
  | `(db[ {$x:term} ])   => `($x)

namespace Examples

macro "#show" t:term : command => `(#eval IO.println $t)

def idTerm    : Term := db[λ. 0]
def constTerm : Term := db[λ. λ. 1]

-- Church numerals: c n = λs.λz. sⁿ z
def c (n : Nat) : Term :=
  let rec build : Nat → Term
    | 0     => .var 0
    | n + 1 => .app (.var 1) (build n)
  .abs (.abs (build n))

-- Church booleans
def tru  : Term := db[λ. λ. 1]
def fls  : Term := db[λ. λ. 0]
def test : Term := db[λ. λ. λ. 2 1 0]
def and  : Term := db[λ. λ. 1 0 {fls}]
def pair : Term := db[λ. λ. λ. 0 2 1]
def fst  : Term := db[λ. 0 {tru}]
def snd  : Term := db[λ. 0 {fls}]

-- Arithmetic on Church numerals
def scc   : Term := db[λ. λ. λ. 1 (2 1 0)]
def plus  : Term := db[λ. λ. λ. λ. 3 1 (2 1 0)]
def times : Term := db[λ. λ. 1 ({plus} 0) {c 0}]
def iszro : Term := db[λ. 0 (λ. {fls}) {tru}]

-- Predecessor (Section 5.2, Figure 5-1)
def zz  : Term := db[{pair} {c 0} {c 0}]
def ss  : Term := db[λ. {pair} ({snd} 0) ({plus} {c 1} ({snd} 0))]
def prd : Term := db[λ. {fst} (0 {ss} {zz})]

-- Subtraction and equality (Exercises 5.2.5, 5.2.7)
def sub   : Term := db[λ. λ. 0 {prd} 1]
def equal : Term := db[λ. λ. {and} ({iszro} ({sub} 1 0)) ({iszro} ({sub} 0 1))]

-- Recursion (Z combinator, call-by-value fix)
-- fix = λf. (λx. f (λy. x x y)) (λx. f (λy. x x y))
def fix : Term := db[λ. (λ. 1 (λ. 1 1 0)) (λ. 1 (λ. 1 1 0))]

-- Factorial: g = λfct. λn. equal n c0 c1 (times n (fct (prd n)))
def g : Term := db[λ. λ. ({equal} 0 {c 0}) {c 1} ({times} 0 (1 ({prd} 0)))]
def factorial : Term := db[{fix} {g}]

-- Tests
#show eval db[{idTerm} {idTerm}]
#show shift 2 0 db[0]
#show shift 2 0 db[λ. 0]
#show eval db[{test} {tru} {c 1} {c 2}]
#show eval db[{and} {tru} {tru}]
#show eval db[{and} {tru} {fls}]
#show eval db[{fst} ({pair} {c 1} {c 2})]
#show eval db[{equal} {c 3} {c 3}]
#show eval db[{equal} {c 3} {c 2}]
#show eval db[{sub} {c 3} {c 1}]

end Examples

end Chapter06
