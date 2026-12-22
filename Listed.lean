import RowsChecked

/-! First-hit and local seam properties of the listed paths. These
    properties do not assert disjointness or exhaustiveness. -/
namespace CoverToChains.Concrete.Blue
open S8Blue SuperpermLowerBounds Hunter PreimageChain IntervalBound

structure Local (p : Path) (a b T budget : Nat) : Prop where
  nonempty : p ≠ []
  sizes : ∀ x ∈ p, 1 ≤ x.len ∧ x.len ≤ 7
  links : ∀ j ∈ seams edge p, j = 3
  spare : holes NRow.len p ≤ budget
  minimal : Minimal T (p.map (scoreAt NRow.len a b))

/-- All descendants are tested under prices prescribed by their own
    parent, with the cumulative hole budget reduced at every step. -/
def Recorded : Nat → Nat → Nat → Nat → Nat → Spec → Prop
  | 0,_,_,_,_,_ => False
  | d+1,a,b,t,h,.node c kids =>
    Local (mark c) a b t h ∧
    ∀ u ∈ kids, Recorded d (scale c) (coef c) (7*coef c-scale c+1)
      (h-holes NRow.len (mark c)) u

theorem facts {a b t h c : Nat} (ok : hit a b t c = true) (budget : lost c ≤ h) :
    Local (mark c) a b t h ∧ (mark c).length = rowCount c ∧ holes NRow.len (mark c) = lost c := by
  have v := numeric ok
  have fit := fit_code v.legal
  rw [v.total] at fit
  let firstV := vertex (Cut40.unpack 8 (first c))
  obtain ⟨size,count,range⟩ := dimensions fit (instructions c) firstV
  change (mark c).length = rowCount c at size
  change holes NRow.len (mark c) = lost c at count
  refine ⟨⟨?_,range,every_seam v.legal _ _,count.trans_le budget,threshold v _⟩,size,count⟩
  intro eq
  rw [eq,List.length_nil] at size
  exact Nat.ne_of_lt v.nonempty size

theorem recorded {d a b t h : Nat} {p : Spec} (ok : validate d a b t h p = true) :
    Recorded d a b t h p := by
  induction d generalizing a b t h p with
  | zero => contradiction
  | succ d ih =>
    cases p with
    | node c kids =>
      simp only [validate,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at ok
      obtain ⟨e,_,eq⟩ := facts ok.1.2 ok.1.1
      rw [Recorded,eq]
      exact ⟨e,fun u mem => ih (ok.2 _ mem)⟩

theorem root_local {p : Spec} (ok : tested p = true) :
    Recorded 3 5 11 72 343 p ∧
    Local (path p) 5 11 72 343 ∧
    40 < (path p).length ∧
    ∃ x r, path p = x::r ∧ x.entry = idVtx 8 := by
  obtain ⟨start,valid⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨recorded valid,?_⟩
  cases p with
  | node c kids =>
    simp only [headStart,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at start
    simp only [validate,Bool.and_eq_true,Nat.ble_eq] at valid
    obtain ⟨e,len,_⟩ := facts valid.1.2 valid.1.1
    rw [path,len]
    refine ⟨e,start.2,?_⟩
    unfold mark
    rw [start.1]
    cases eq : rowCount c with
    | zero => omega
    | succ n => exact ⟨_,_,rfl,by change vertex (Cut40.unpack 8 2271560481) = idVtx 8; decide +kernel⟩

#print axioms recorded
#print axioms root_local
end CoverToChains.Concrete.Blue
