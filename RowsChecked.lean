import SeamFacts

/-! Turn the five simultaneous column checks into statements about
    actual paths, including every proper subinterval under the price
    assigned by the parent. -/
namespace CoverToChains.Concrete.Blue
open S8Blue SuperpermLowerBounds Hunter PreimageChain IntervalBound

def LegalCode (s n : Nat) :=
  ∀ i < n, raw s i ≤ 6 ∧ raw (s/8) i ≤ 4

theorem raw_next (s i : Nat) : raw (s/64) i = raw s (i+1) := by
  unfold raw
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    Nat.mul_succ,Nat.add_comm (6*i),Nat.pow_add]

theorem tally_next (s i : Nat) : count s (i+1) = s%8 + count (s/64) i := by
  induction i with
  | zero => simp [count,raw]
  | succ i ih =>
    rw [count,ih,count,raw_next,Nat.add_assoc]

variable {s n h a b T : Nat}

theorem drop_code (ok : LegalCode s (n+1)) : LegalCode (s/64) n := by
  intro i hi
  rw [raw_next,show s/64/8 = s/8/64 by simp [Nat.div_div_eq_div_mul],raw_next]
  exact ok (i+1) (by omega)

theorem fit_code (ok : LegalCode s n) : count s n ≤ 6*n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e := ih (fun i hi => ok i (by omega))
    have u := (ok n (by omega)).1
    rw [count]; omega

theorem row_at (ok : LegalCode s (n+1)) (tot : count s (n+1) = h) :
    takeHoles n h s = s%8 ∧ s%8 ≤ 6 ∧ count (s/64) n = h - takeHoles n h s := by
  have p : s%8 ≤ 6 := (ok 0 (by omega)).1
  rw [tally_next] at tot
  have := fit_code (drop_code ok)
  unfold takeHoles
  omega

theorem holes_before (ok : LegalCode s n) (tot : count s n = h)
    (v : Vtx 8) (i : Nat) (hi : i ≤ n) :
    holes NRow.len ((buildMark n h s v).take i) = count s i := by
  induction n generalizing s h v i with
  | zero => simp [buildMark,holes,show i = 0 by omega,count]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := row_at ok tot
    cases i with
    | zero => simp [holes,count]
    | succ i =>
      let x : R := ⟨v,7-takeHoles n h s⟩
      have w := ih (drop_code ok) c (nextVertex x s) i (by omega)
      rw [buildMark,List.take_succ_cons,tally_next]
      change 7-(7-takeHoles n h s) + holes NRow.len
        ((buildMark n _ (s/64) (nextVertex x s)).take i) = _
      rw [w]; omega

theorem every_seam (ok : LegalCode s n) (h : Nat) (v : Vtx 8) :
    ∀ j ∈ seams edge (buildMark n h s v), j = 3 := by
  induction n generalizing s h v with
  | zero => simp [buildMark,seams]
  | succ n ih =>
    let x : R := ⟨v,7-takeHoles n h s⟩
    let u := h-takeHoles n h s
    have link := ih (drop_code ok) u (nextVertex x s)
    have top : (s/8)%8 ≤ 4 := (ok 0 (by omega)).2
    change ∀ j ∈ seams edge (x :: buildMark n u (s/64) (nextVertex x s)), j = 3
    cases n with
    | zero => simp [buildMark,seams]
    | succ n =>
      rw [buildMark] at link ⊢
      intro j hj
      rw [seams,List.mem_cons] at hj
      rcases hj with rfl|hj
      · exact next_edge x s _ top
      · exact link j hj

theorem threshold (ok : Numeric a b T n h s) (v : Vtx 8) :
    Minimal T ((buildMark n h s v).map (scoreAt NRow.len a b)) := by
  let p := buildMark n h s v
  have fit := fit_code ok.legal
  rw [ok.total] at fit
  obtain ⟨plen,ph,_⟩ := dimensions fit s v
  have whole :
      (p.map (scoreAt NRow.len a b)).sum = (↑(a*n) : Int) - ↑(b*h) := by
    have e := sum_score NRow.len a b p
    change p.length = n at plen
    change holes NRow.len p = h at ph
    rw [plen,ph,← Int.natCast_mul,← Int.natCast_mul] at e
    exact e
  have final := ok.last
  have pos := ok.pos
  apply (first_hit_iff (by omega : 0 < (T : Int))).mpr
  change FirstHit _ (p.map _)
  refine ⟨by rw [whole]; omega,?_⟩
  intro l t e ne nt
  have len : n = l.length + t.length := by
    have u := congrArg List.length e
    rw [List.length_map,List.length_append] at u
    exact plen.symm.trans u
  have ll := List.length_pos_iff.mpr ne
  have lt := List.length_pos_iff.mpr nt
  have good := ok.bounds (l.length-1) (by omega)
  rw [Nat.sub_add_cancel ll] at good
  have q := congrArg (List.take l.length) e
  rw [← List.map_take,List.take_left] at q
  have part : l.sum = (↑(a*l.length) : Int) - ↑(b * count s l.length) := by
    have w := sum_score NRow.len a b (p.take l.length)
    unfold val at w
    rw [q,List.length_take,plen,Nat.min_eq_left (by omega),
        holes_before ok.legal ok.total v l.length (by omega),← Int.natCast_mul,
        ← Int.natCast_mul] at w
    exact w
  rw [whole,part]
  omega

#print axioms holes_before
#print axioms every_seam
#print axioms threshold
end CoverToChains.Concrete.Blue
