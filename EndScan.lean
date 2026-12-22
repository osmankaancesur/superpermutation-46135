import Indexed
/-! Traverse both ends of each mark using the precomputed tables. -/
namespace CoverToChains.Concrete.Indexed
open SuperpermLowerBounds Hunter IntervalBound IntervalBound.Traversal

/-- Failure propagates. The successful value is a diagnostic count. -/
def tally (f : Cell → Option ℕ) : List Cell → ℕ → Option ℕ
  | [], n => some n
  | x :: xs, n =>
    match f x with
    | none => none
    | some c => tally f xs (n+c)

theorem tally_ok {f : Cell → Option ℕ} {l : List Cell} {i j : ℕ}
    (h : tally f l i = some j) {c : Cell} (hc : c ∈ l) : ∃ k, f c = some k := by
  induction l generalizing i with
  | nil => simp at hc
  | cons x t ih =>
    rw [tally] at h
    split at h
    · contradiction
    · rename_i n hn
      rcases List.mem_cons.mp hc with rfl|ht
      · exact ⟨_,hn⟩
      · exact ih h ht

def endScan (d : Label) (b : Bool) : ℕ → Option ℕ → ℕ → Int → Option ℕ
  | 0, _, _, _ => some 0
  | n+1, index, seen, z =>
    tally (fun c =>
      let v := z + scoreAt NRow.len d.a d.b c.row
      if v ≤ 0 ∨ c.bits &&& seen ≠ 0 then some 0
      else if v ≤ d.G then
        (endScan d b n (some c.dest) (seen ||| c.bits) v).map (· + 1)
      else none) (candidates b index) 0

theorem boundary (b : Bool) (m p : Path) (x : R) :
    border b m (p ++ [x]) = some x := by
  cases b
  · simp [border,← List.append_assoc]
  · simp [border]

theorem endScan_ok (d : Label) (b : Bool) (M : Marks) (m : Path)
    {n : ℕ} {p : Path} {z : Int} {k : ℕ}
    (run : endScan d b n ((border b m p).map (away b))
      (occupied M.flatten ||| occupied p) z = some k) :
    cap (armFrom (build M.flatten) m b) (scoreAt NRow.len d.a d.b) d.G none n p z = true := by
  induction n generalizing p z k with
  | zero => rfl
  | succ n ih =>
    rw [cap,List.all_eq_true]
    intro x hx
    dsimp only
    simp only [Option.any_none,Bool.false_eq_true,or_false]
    split
    · rfl
    · rename_i pos
      simp only [armFrom,List.mem_filter,Bool.and_eq_true] at hx
      obtain ⟨inPool,⟨near,unused⟩,fresh⟩ := hx
      rw [endScan] at run
      obtain ⟨c,hc⟩ := tally_ok run (candidates_ok inPool near)
      simp only [cell,pos,masks_free unused fresh,ne_eq,not_true_eq_false,or_self,if_false] at hc
      change (if z + scoreAt NRow.len d.a d.b x ≤ d.G then
        (endScan d b n (some (away b x)) (occupied M.flatten ||| occupied p ||| mask x)
          (z + scoreAt NRow.len d.a d.b x)).map (· + 1) else none) = some c at hc
      by_cases limit : z + scoreAt NRow.len d.a d.b x ≤ d.G
      · rw [if_pos limit] at hc
        rw [Bool.and_eq_true]
        refine ⟨decide_eq_true limit,?_⟩
        apply ih (k := c-1)
        rw [boundary,Option.map_some,more,← Nat.or_assoc]
        obtain ⟨j,jh,jc⟩ := Option.map_eq_some_iff.mp hc
        simpa [← jc] using jh
      · rw [if_neg limit] at hc
        contradiction

def singleEnd (d : Label) (bits : ℕ) (m : Path) (b : Bool) : Option ℕ :=
  let u := charge d m b
  if u < 0 then none
  else if u = d.G then some 0
  else endScan d b 40320 ((border b m []).map (away b)) bits (d.G-u)

theorem singleEnd_ok {d : Label} {M : Marks} {m : Path} {b : Bool} {k : ℕ}
    (h : singleEnd d (occupied M.flatten) m b = some k) : checkArm d M m b = true := by
  simp only [singleEnd] at h
  simp only [checkArm,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  split at h
  · contradiction
  · rename_i pos
    refine ⟨by omega,?_⟩
    split at h
    · exact Or.inl (by assumption)
    · right
      apply endScan_ok d b M m (k := k)
      simpa [occupied,pack] using h

def endCount (d : Label) (M : Marks) : Option ℕ := do
  let maskM := occupied M.flatten
  let counts ← M.mapM fun m => do
    let l ← singleEnd d maskM m true
    let r ← singleEnd d maskM m false
    return l+r
  return counts.sum

theorem map_good {X Y : Type} {l : List X} {f : X → Option Y} {t : List Y}
    {x : X} (ok : l.mapM f = some t) (mem : x ∈ l) : ∃ y, f x = some y := by
  induction l generalizing t with
  | nil => simp at mem
  | cons z r ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨w,hw,s,hs,_⟩ := ok
    rcases List.mem_cons.mp mem with rfl|h
    · exact ⟨_,hw⟩
    · exact ih hs h

theorem endCount_ok {d : Label} {M : Marks} {k : ℕ}
    (h : endCount d M = some k) :
    (M.all fun m => checkArm d M m true && checkArm d M m false) = true := by
  rw [List.all_eq_true]
  intro m hm
  simp only [endCount,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at h
  obtain ⟨t,ht,_⟩ := h
  obtain ⟨y,hy⟩ := map_good ht hm
  simp only [Option.bind_eq_some_iff] at hy
  obtain ⟨l,left,r,right,_⟩ := hy
  exact Eq.mpr (Bool.and_eq_true _ _) ⟨singleEnd_ok left, singleEnd_ok right⟩

#print axioms endScan_ok
#print axioms endCount_ok
end CoverToChains.Concrete.Indexed
