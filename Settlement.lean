import WalkSound

/-! Convert a ledger, possibly containing repeated marks, to a
    pair of price functions on paths. Use the minimum on each side.
    In particular no uniqueness of any proposed label is assumed. -/
namespace CoverToChains.Concrete.W
open S8Blue S8Blue.Words S8Blue.Walk SuperpermLowerBounds Hunter PreimageChain IntervalBound
open IntervalBound.Traversal CoverToChains.Concrete.Blue

variable {M S : Stack} {c : Nat} {u : Fees}

theorem same_length (h : Paid c M S u) : u.length = (listOf S).length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem chosen (read : Read M) (ok : Proper M) (paid : Paid c M S u) (incl : S ⊆ M)
    (m : Path) (b : Bool) :
    let n := minimum m b ((listOf S).zip u)
    (n = 262144 ∧ m ∉ listOf S) ∨
    Claim (context c M b) m n ∧ n < 262144 := by
  induction paid with
  | nil => exact .inl ⟨rfl,by simp [listOf]⟩
  | @cons s S l r u L R _ ih =>
    have mem := incl List.mem_cons_self
    have next := ih (fun x hx => incl (List.mem_cons_of_mem _ hx))
    dsimp only [listOf,List.map_cons,List.zip_cons_cons] at next ⊢
    rw [minimum.eq_def]
    simp only [List.map_cons,List.zip_cons_cons]
    by_cases eq : m = decode s
    · subst m
      rw [if_pos rfl]
      have bill : Side (context c M b) s (if b then l else r) := by
        cases b
        · exact R
        · exact L
      have cl := side_ok read ok mem bill
      have lt : (if b then l else r) < 262144 :=
        Nat.lt_of_le_of_lt bill.1 (Nat.mod_lt _ (by decide))
      right
      rcases next with h|h
      · rw [h.1,min_eq_left (Nat.le_of_lt lt)]
        exact ⟨cl,lt⟩
      rcases min_choice (if b then l else r)
          (minimum (decode s) b ((S.map decode).zip u)) with p|p
      · rw [p]; exact ⟨cl,lt⟩
      · rw [p]; exact h
    rw [if_neg eq]
    exact next.imp_left (fun h => ⟨h.1,by simp [eq,h.2]⟩)

def bill (c : Nat) (M : Stack) (u : Fees) :=
  priced u (listOf M) (scale c) (coef c) (capG c)

theorem charges (read : Read M) (ok : Proper M) (paid : Paid c M M u)
    {m : Path} (mem : m ∈ listOf M) (b : Bool) :
    Claim (context c M b) m (charge (bill c M u) m b) := by
  rw [bill,charge_eq _ _ _ _ mem]
  exact ((chosen read ok paid (by exact fun _ h => h) m b).resolve_left
    (fun h => h.2 mem)).1

theorem no_more (paid : Paid c M M u) :
    ((listOf M).map (fun m => charge (bill c M u) m true +
      charge (bill c M u) m false)).sum ≤ (total u : Int) := by
  apply charge_le (same_length paid)
  rintro ⟨m,l,r⟩ h
  have mem : m ∈ listOf M := List.of_mem_zip h |>.1
  have e := min_member h true
  have f := min_member h false
  dsimp only [bill]
  rw [charge_eq _ _ _ _ mem,charge_eq _ _ _ _ mem]
  simp only [if_true,Bool.false_eq_true,if_false] at e f
  omega

def Counted (M : Stack) :=
    (listOf M).flatten.length = (M.map fun s => rowCount s.code).sum ∧
    holes NRow.len (listOf M).flatten = (M.map fun s => lost s.code).sum

theorem strict70 (count : Counted M) (paid : Paid c M M u) (ok : budget c M u = true) :
    ((listOf M).map (fun m => val (scoreAt NRow.len (scale c) (coef c)) m +
        charge (bill c M u) m true + charge (bill c M u) m false)).sum <
      70*(11*(scale c : Int)-5*coef c) + (7*coef c-scale c) := by
  have d := no_more paid
  have q := total_score NRow.len (scale c) (coef c) 0 (listOf M)
  unfold net at q
  simp only [Int.sub_zero,Int.zero_mul] at q
  have e : ((listOf M).map (fun m => val (scoreAt NRow.len (scale c) (coef c)) m)).sum =
      (scale c : Int) * (listOf M).flatten.length -
      (coef c : Int) * holes NRow.len (listOf M).flatten := q
  simp only [Walk.budget,Nat.ble_eq] at ok
  simp only [Int.add_assoc]
  rw [List.sum_map_add,e,count.1,count.2,← Int.natCast_mul,← Int.natCast_mul]
  refine lt_of_le_of_lt (add_le_add_right d _) ?_
  omega

#print axioms chosen
#print axioms charges
#print axioms strict70
end CoverToChains.Concrete.W
