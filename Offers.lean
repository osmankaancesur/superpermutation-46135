import Walk
import Sheets

/-! A second choice of charges for the same marks, child lists, slopes
    and gap bounds. Here use the original, unweakened multiplier 70. -/
namespace S8Blue.Walk
open S8Blue.Words

def context (c : Nat) (M : Stack) (back : Bool) : Context :=
  ⟨scale c,coef c,capG c,back,M⟩

inductive Paid (c : Nat) (M : Stack) : Stack → Fees → Prop
  | nil : Paid c M [] []
  | cons {s S l r u} (left : Side (context c M true) s l)
      (right : Side (context c M false) s r)
      (more : Paid c M S u) : Paid c M (s::S) ((l,r)::u)

def budget (c : Nat) (M : Stack) (u : Fees) :=
  let rows := (M.map fun s => rowCount s.code).sum
  let holes := (M.map fun s => lost s.code).sum
  Nat.ble (scale c * rows + total u + 343 * coef c + 1)
    (769 * scale c + coef c * holes)

inductive Each (P : Spec → Sheet → Prop) : List Spec → List Sheet → Prop
  | nil : Each P [] []
  | cons {x y u v} (node : P x y) (rest : Each P u v) : Each P (x::u) (y::v)

theorem link {P : Spec → Sheet → Prop} {a b u v} (p : Each P a u) (q : Each P b v) :
    Each P (a++b) (u++v) := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h ih

def Has : Nat → Stack → Spec → Sheet → Prop
  | 0,_,_,_ => False
  | n+1,M,.node c kids,.node t sheets =>
    let L := (⟨c,t⟩ : Source)::M
    ∃ u : Fees, Paid c L L u ∧ budget c L u = true ∧ Each (Has n L) kids sheets

theorem offer {d c t : Nat} {M : Stack} {u : Fees} {kids sheets}
    (p : Paid c (⟨c,t⟩::M) (⟨c,t⟩::M) u)
    (q : budget c (⟨c,t⟩::M) u = true)
    (r : Each (Has d (⟨c,t⟩::M)) kids sheets) :
    Has (d+1) M (.node c kids) (.node t sheets) :=
  ⟨u,p,q,r⟩

#print axioms offer
#print axioms link
end S8Blue.Walk
