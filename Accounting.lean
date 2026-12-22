import Std

/-!
Arithmetic and interval lemmas used in the disjoint-interval method for n = 8.
This file is independent of Mathlib and of the search code. It proves no
coverage hypothesis about the C++ enumerators. In particular these are not
an end-to-end Lean proof of a lower bound on superpermutations.
-/
namespace IntervalBound

/-- R,H = row and hole totals before trimming. P = excess.
    u counts single-row free attachments, f counts longer free attachments.
    r,h,q are row, hole and chain totals after trimming. -/
theorem trim (R H P u f r h q : Int)
    (cost : R + P ≤ 769) (count : H = 7 * (R - 720))
    (hu : 0 ≤ u) (hf : 0 ≤ f) (hp : 0 ≤ P)
    (tr : r = R - u - 2*f) (th : h ≤ H - u - 8*f)
    (tq : q ≤ 1 + P + f) :
    420 ≤ r-h-6*q ∧ h+7*q ≤ 350-f ∧ h ≤ 343 := by
  omega

theorem price (r h q a b : Int) (ha : 0 ≤ a) (hb : a ≤ b)
    (h1 : 420 ≤ r-h-6*q) (h2 : h+7*q ≤ 350) :
    770*a-350*b ≤ a*r-b*h-(7*b-a)*q := by
  have v := Int.mul_le_mul_of_nonneg_left h1 ha
  have u := Int.mul_le_mul_of_nonneg_left h2 (show 0 ≤ b-a by omega)
  grind

/-- Each list entry is a row's score. -/
def Positive (x : List Int) : Prop :=
  ∀ a b, x = a ++ b → a ≠ [] → 0 < a.sum

/-- All proper consecutive subintervals miss the threshold. -/
def Minimal (T : Int) (x : List Int) : Prop :=
  T ≤ x.sum ∧ ∀ a y b, x = a ++ y ++ b → y.length < x.length → y.sum < T

theorem minimal_exists (T : Int) (x : List Int) (hx : T ≤ x.sum) :
    ∃ a y b, x = a ++ y ++ b ∧ Minimal T y := by
  by_cases h : ∀ a y b, x = a ++ y ++ b → y.length < x.length → y.sum < T
  · exact ⟨[], x, [], by simp, hx, h⟩
  · have aux : ∃ a y b, x = a ++ y ++ b ∧ y.length < x.length ∧ T ≤ y.sum := by
      apply Classical.byContradiction
      intro bad
      apply h
      intro a y b e l
      exact Int.lt_of_not_ge (fun hy => bad ⟨a,y,b,e,l,hy⟩)
    obtain ⟨a,y,b,e,l,hy⟩ := aux
    obtain ⟨c,z,d,g,hz⟩ := minimal_exists T y hy
    exact ⟨a++c,z,d++b,by simp [e,g,List.append_assoc],hz⟩
termination_by x.length

theorem positive_prefix {T : Int} {x : List Int} (h : Minimal T x) : Positive x := by
  intro a b e ha
  have lb : b.length < x.length := by
    rw [e,List.length_append]
    have := List.length_pos_iff.mpr ha
    omega
  have u := h.2 a b [] (by simpa using e) lb
  have v := h.1
  rw [e,List.sum_append] at v
  omega

theorem minimal_reverse {T : Int} {x : List Int} (h : Minimal T x) :
    Minimal T x.reverse := by
  refine ⟨by simpa using h.1, ?_⟩
  intro a y b e l
  have u := h.2 b.reverse y.reverse a.reverse (by
    have z := congrArg List.reverse e
    simpa [List.append_assoc] using z) (by simpa using l)
  simpa using u

/-- The two tests used at the first hit. -/
def FirstHit (T : Int) (x : List Int) : Prop :=
  T ≤ x.sum ∧ ∀ a b, x = a ++ b → a ≠ [] → b ≠ [] →
    0 < a.sum ∧ a.sum < T ∧ x.sum - a.sum < T

theorem first_hit_iff {T : Int} {x : List Int} (hT : 0 < T) :
    Minimal T x ↔ FirstHit T x := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro a b e ha hb
    have hla := List.length_pos_iff.mpr ha
    have hlb := List.length_pos_iff.mpr hb
    have le : x.length = a.length + b.length := by simp [e]
    have sa := h.2 [] a b (by simpa using e) (by omega)
    have sb := h.2 a b [] (by simpa using e) (by omega)
    refine ⟨positive_prefix h a b e ha,sa,?_⟩
    rw [e,List.sum_append]
    omega
  · intro h
    refine ⟨h.1, ?_⟩
    intro a y b e l
    by_cases hy : y = []
    · simpa [hy] using hT
    by_cases hb : b = []
    · have ha : a ≠ [] := by
        intro bad
        simp [e,bad,hb] at l
      have z := h.2 a y (by simpa [hb] using e) ha hy
      rw [e,hb,List.append_nil,List.sum_append] at z
      omega
    have u := h.2 (a++y) b e (by simp [hy]) hb
    rw [List.sum_append] at u
    by_cases ha : a = []
    · simpa [ha] using u.2.1
    have v := h.2 a (y++b) (by simpa [List.append_assoc] using e) ha (by simp [hy])
    omega

theorem high_chain (F : List (List Int)) (hne : F ≠ [])
    (h : 72 * (F.length : Int) ≤ (F.map List.sum).sum) :
    ∃ x ∈ F, 72 ≤ x.sum := by
  induction F with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hx : 72 ≤ x.sum
    · exact ⟨x,by simp,hx⟩
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one,List.map_cons,List.sum_cons] at h
    have hrest : xs ≠ [] := by
      intro hz
      simp [hz] at h
      omega
    obtain ⟨y,hy,hs⟩ := ih hrest (by omega)
    exact ⟨y,by simp [hy],hs⟩

theorem critical (F : List (List Int)) (hne : F ≠ [])
    (r h : Int) (score : (F.map List.sum).sum = 5*r-11*h)
    (h1 : 420 ≤ r-h-6*(F.length : Int)) (h2 : h+7*(F.length : Int) ≤ 350) :
    ∃ x ∈ F, ∃ a y b, x = a ++ y ++ b ∧ FirstHit 72 y := by
  have z := price r h F.length 5 11 (by decide) (by decide) h1 h2
  obtain ⟨x,hx,hs⟩ := high_chain F hne (by omega)
  obtain ⟨a,y,b,e,m⟩ := minimal_exists 72 x hs
  exact ⟨x,hx,a,y,b,e,(first_hit_iff (by decide)).mp m⟩

/-- On a residual interval, positive-prefix suffixes suffice to bound its score. -/
theorem residual (G : Int) (x : List Int)
    (test : ∀ a y, x = a ++ y → Positive y → y.sum ≤ G) :
    x.sum ≤ G := by
  by_cases pos : Positive x
  · exact test [] x (by simp) pos
  have aux : ∃ a b, x = a ++ b ∧ a ≠ [] ∧ a.sum ≤ 0 := by
    apply Classical.byContradiction
    intro bad
    apply pos
    intro a b e n
    exact Int.lt_of_not_ge (fun hn => bad ⟨a,b,e,n,hn⟩)
  obtain ⟨a,b,e,n,hn⟩ := aux
  have l : b.length < x.length := by
    rw [e,List.length_append]
    have := List.length_pos_iff.mpr n
    omega
  have hb := residual G b (by
    intro c y he pos
    exact test (a++c) y (by simp [e,he,List.append_assoc]) pos)
  rw [e,List.sum_append]
  omega
termination_by x.length

/-- An extension that scores more than U stays positive after adding G-U. -/
theorem arm (U G : Int) (x : List Int)
    (tails : ∀ a b, x = a ++ b → b.sum ≤ G)
    (test : (∀ a b, x = a ++ b → a ≠ [] → 0 < G-U+a.sum) → G-U+x.sum ≤ G) :
    x.sum ≤ U := by
  apply Classical.byContradiction
  intro bad
  have hi := test (by
    intro a b e _
    have z := tails a b e
    rw [e,List.sum_append] at bad
    omega)
  omega

/-- t forced intervals in u chains. All other chains contribute at most zero.
    S is the score above tariff of the whole family, P the forced score. -/
theorem by_segments (P t u G C X S : Int)
    (hu : 1 ≤ u) (hg : G ≤ C) (lower : X ≤ S)
    (upper : S ≤ P+(t+u)*G-u*C) (strict : P+(t+1)*G-C < X) :
    False := by
  have := Int.mul_le_mul_of_nonneg_left hg (show 0 ≤ u-1 by omega)
  grind

theorem by_arms (P u U C X S : Int)
    (hu : 1 ≤ u) (hc : 0 ≤ C) (lower : X ≤ S)
    (upper : S ≤ P+U-u*C) (strict : P+U-C < X) :
    False := by
  have := Int.mul_le_mul_of_nonneg_right hu hc
  grind

end IntervalBound

#print axioms IntervalBound.critical
#print axioms IntervalBound.residual
#print axioms IntervalBound.arm
#print axioms IntervalBound.by_segments
#print axioms IntervalBound.by_arms
