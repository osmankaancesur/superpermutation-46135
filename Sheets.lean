import WordOps

/-! A sheet supplies one proposed entry per row. The subtrees of
    the sheet and of the manifest must have exactly the same shape. -/
namespace S8Blue.Words

def both {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => p a b && both p as bs
  | _, _ => false

theorem both_join {α β : Type} {p : α → β → Bool} {a b : List α} {u v : List β}
    (x : both p a u = true) (y : both p b v = true) :
    both p (a++b) (u++v) = true := by
  induction a generalizing u with
  | nil => cases u with
    | nil => exact y
    | cons => contradiction
  | cons s a ih =>
    cases u with
    | nil => contradiction
    | cons t u =>
      rw [both,Bool.and_eq_true] at x
      rw [List.cons_append,List.cons_append,both,x.1,ih x.2]
      rfl

inductive Sheet where
  | node (t : Nat) (children : List Sheet)

def aligns : Nat → Spec → Sheet → Bool
  | 0,_,_ => false
  | n+1,.node c kids,.node t sheets =>
    verified c t && both (aligns n) kids sheets

def aligned (u : List Spec) (v : List Sheet) := both (aligns 3) u v

theorem glue {a b : List Spec} {u v : List Sheet}
    (x : aligned a u = true) (y : aligned b v = true) :
    aligned (a++b) (u++v) = true := both_join x y

#print axioms glue
end S8Blue.Words
