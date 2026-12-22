import Certificate

/-!
How much slack does a cover leave? This module uses the same finite evidence
as Certificate. The numbers 72 and 343 have to match the external root and
residual enumerations. All assertions about exclusion are conditional.
-/

namespace IntervalBound

/-- It suffices to check the two endpoints of the allowed range of prices. -/
theorem interpolate (r h q a b k : Int) (_ha : 0 < a) (hb : a < b)
    (slope : 5*b ≤ 11*a) (end1 : 6*k ≤ r-h-6*q) (end2 : 72*q ≤ 5*r-11*h) :
    k*(11*a-5*b) ≤ a*r-b*h-(7*b-a)*q := by
  have x := Int.mul_le_mul_of_nonneg_left end1 (show 0 ≤ 11*a-5*b by omega)
  have y := Int.mul_le_mul_of_nonneg_left end2 (show 0 ≤ b-a by omega)
  grind

variable {α : Type} (width : α → Nat) (w : α → α → Nat)

theorem blocks_le {X Y : List α} (sub : X.Sublist Y) :
    blocks width X ≤ blocks width Y := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [blocks,List.map_cons,List.sum_cons] at ih ⊢; omega
  | cons_cons _ _ ih => simp only [blocks,List.map_cons,List.sum_cons] at ih ⊢; omega

structure Endpoints (F : List (List α)) (k : Nat) : Prop where
  links : Simple w F
  sizes : ∀ x ∈ F.flatten, 1 ≤ width x ∧ width x ≤ 7
  nonempty : 0 < F.length
  holes_le : holes width F.flatten ≤ 343
  end1 : 6*k + holes width F.flatten + 6*F.length ≤ F.flatten.length
  end2 : 72*F.length + 11*holes width F.flatten ≤ 5*F.flatten.length

theorem meets_prices {F : List (List α)} {k : Nat} (hf : Endpoints width w F k) :
    Priced width F k := by
  intro a b ha hb hs
  have e := hf.end1
  have f := hf.end2
  rw [total_score]
  apply interpolate _ _ _ _ _ _ ha hb hs <;> omega

theorem can_start {F : List (List α)} {k : Nat} (hf : Endpoints width w F k) :
    ∃ x ∈ F, ∃ a y b, x = a ++ y ++ b ∧ FirstHit 72 (y.map (rowScore width)) := by
  let Q := F.map (List.map (rowScore width))
  have n : Q.length = F.length := by simp [Q]
  have h := hf.end2
  have ne : Q ≠ [] := by
    intro e
    have hn := hf.nonempty
    rw [e,List.length_nil] at n
    omega
  have eq : (Q.map List.sum).sum = _ := allScores width F
  obtain ⟨x,hx,hs⟩ := high_chain Q ne (by omega)
  obtain ⟨a,y,b,e,m⟩ := minimal_exists 72 x hs
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,v,hz',h',rfl⟩ := List.map_eq_append_iff.mp e
  obtain ⟨u₁,u₂,e',rfl,rfl⟩ := List.map_eq_append_iff.mp h'
  exact ⟨z,hz,u₁,u₂,v,by rw [hz',e'],(first_hit_iff (by decide)).mp m⟩

theorem exclude_endpoints {F : List (List α)} {k : Nat} (hf : Endpoints width w F k)
    (tree : AllRoots width F k) : False := by
  obtain ⟨x,hx,a,y,b,e,m⟩ := can_start width w hf
  exact certified_excludes width (meets_prices width w hf)
    (tree x hx a y b e m) (first_place (e ▸ hx))

/-- Budget T = 770+d. The unused count is s = T-J.
The cut loses L blocks. Its second slack t = 6*s-L is nonnegative. -/
theorem from_slack {L : List α} {F : List (List α)} {d s t k : Nat}
    (cut : Cut width w L (770+d) F) (size : 5040 ≤ blocks width L)
    (len : ∀ x ∈ L, 1 ≤ width x ∧ width x ≤ 7)
    (eq1 : s + useCount F = 770+d)
    (eq2 : t + blocks width L = 6*s + blocks width F.flatten)
    (hk : 0 < k) (left : 6*k+6*d ≤ 420+t) (right : 72*d ≤ 6*s+11*t) :
    Endpoints width w F k := by
  have ll : ∀ x ∈ F.flatten, 1 ≤ width x ∧ width x ≤ 7 :=
    fun x hx => len x (cut.sub.subset hx)
  have massEq := mass width F.flatten (fun x hx => (ll x hx).2)
  have mono : blocks width F.flatten ≤ blocks width L := by
    exact blocks_le width cut.sub
  unfold useCount at eq1
  have h1 : 6*k + holes width F.flatten + 6*F.length ≤ F.flatten.length := by omega
  have nonempty : 0 < F.length := by
    apply Classical.byContradiction
    intro h
    have e := List.eq_nil_of_length_eq_zero (show F.length = 0 by omega)
    simp [e] at h1
    omega
  exact ⟨cut.links,ll,nonempty,by omega,h1,by omega⟩

/-- The special case of a one-unit increase. The final disjunction is
independent of the selected prices at all individual nodes. -/
theorem next_obstruction {L : List α} {F : List (List α)} {s t k : Nat}
    (cut : Cut width w L 771 F) (size : 5040 ≤ blocks width L)
    (len : ∀ x ∈ L, 1 ≤ width x ∧ width x ≤ 7)
    (eq1 : s + useCount F = 771)
    (eq2 : t + blocks width L = 6*s + blocks width F.flatten)
    (hk : 0 < k) (hq : k ≤ 69)
    (proof : Endpoints width w F k → AllRoots width F k) :
    6*s+11*t < 72 ∧ s ≤ 11 ∧ t ≤ 5 := by
  have c : 6*s+11*t < 72 := by
    apply Classical.byContradiction
    intro no
    have p := from_slack width w (d:=1) cut size len eq1 eq2 hk (by omega) (by omega)
    exact exclude_endpoints width w p (proof p)
  have h : blocks width F.flatten ≤ blocks width L :=
    blocks_le width cut.sub
  omega

end IntervalBound

#print axioms IntervalBound.interpolate
#print axioms IntervalBound.exclude_endpoints
#print axioms IntervalBound.from_slack
#print axioms IntervalBound.next_obstruction
