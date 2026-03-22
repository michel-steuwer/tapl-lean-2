-- A simple set type backed by a deduplicated list

abbrev Finset (α : Type) := List α

namespace Finset

def empty {α : Type} : Finset α := []

def mem {α : Type} [BEq α] (s : Finset α) (x : α) : Bool :=
  List.elem x s

def insert {α : Type} [BEq α] (x : α) (s : Finset α) : Finset α :=
  if List.elem x s then s else x :: s

def ofList {α : Type} [BEq α] (l : List α) : Finset α :=
  List.foldl (fun s x => Finset.insert x s) [] l

def toList {α : Type} (s : Finset α) : List α := s

def union {α : Type} [BEq α] (s t : Finset α) : Finset α :=
  List.foldl (fun s x => Finset.insert x s) s t

def diff {α : Type} [BEq α] (s t : Finset α) : Finset α :=
  List.filter (fun x => !List.elem x t) s

def singleton {α : Type} (x : α) : Finset α := [x]

end Finset

instance {α : Type} [BEq α] : Insert α (Finset α) := ⟨Finset.insert⟩

instance {α : Type} : EmptyCollection (Finset α) := ⟨[]⟩

instance {α : Type} [BEq α] : Union (Finset α) := ⟨Finset.union⟩

instance {α : Type} [BEq α] : SDiff (Finset α) := ⟨Finset.diff⟩
