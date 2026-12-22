import Residual
namespace IntervalBound.Traversal
variable {α β : Type} (width : α → Nat) (edge : α → α → Nat)
    (entries : α → List β) (apart : β → β → Prop)

structure Clean (L : List α) : Prop where
  disjoint : (L.flatMap entries).Pairwise apart
  lengths : ∀ x ∈ L, 1 ≤ width x ∧ width x ≤ 7
  spare : holes width L ≤ 343
  links : ∀ t ∈ seams edge L, t = 3

theorem fewer_holes {l r : List α} (h : l.Sublist r) : holes width l ≤ holes width r := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih =>
    simp only [holes,List.map_cons,List.sum_cons] at ih ⊢
    omega
  | cons_cons a h ih =>
    simp only [holes,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem links_tail {x : α} {l : List α} (h : ∀ t ∈ seams edge (x::l), t = 3) :
    ∀ t ∈ seams edge l, t = 3 := by
  cases l with
  | nil => simp [seams]
  | cons y ys =>
    intro t ht
    exact h t (by rw [seams]; exact List.mem_cons_of_mem _ ht)

theorem links_init {l r : List α} (h : ∀ t ∈ seams edge (l ++ r), t = 3) :
    ∀ t ∈ seams edge l, t = 3 := by
  induction l with
  | nil => simp [seams]
  | cons x xs ih =>
    cases xs with
    | nil => simp [seams]
    | cons y ys =>
      have sub := ih (links_tail edge h)
      intro t ht
      rw [seams] at ht
      rcases List.mem_cons.mp ht with e|e
      · exact h t (by simp only [List.cons_append,seams,List.mem_cons]; exact Or.inl e)
      · exact sub t e

theorem clean_interval {a y b : List α} (h : Clean width edge entries apart (a ++ y ++ b)) :
    Clean width edge entries apart y := by
  have sub := (List.sublist_append_right a y).trans (List.sublist_append_left _ b)
  refine ⟨preserve_pairwise entries sub h.disjoint, fun x hx => h.lengths x (sub.subset hx),
    Nat.le_trans (fewer_holes width sub) h.spare, ?_⟩
  have k := links_init edge h.links
  clear h sub
  induction a with
  | nil => exact k
  | cons x xs ih => exact ih (links_tail edge k)

structure Legal (F : List (List α)) : Prop where
  good : Simple edge F
  lengths : ∀ x ∈ F.flatten, 1 ≤ width x ∧ width x ≤ 7
  spare : holes width F.flatten ≤ 343

theorem clean_member {F : List (List α)} (d : (F.flatten.flatMap entries).Pairwise apart)
    (adm : Legal width edge F) {l : List α} (hl : l ∈ F) :
    Clean width edge entries apart l := by
  have sub := List.sublist_flatten_of_mem hl
  exact ⟨preserve_pairwise entries sub d, fun x hx => adm.lengths x (sub.subset hx),
    Nat.le_trans (fewer_holes width sub) adm.spare, (adm.good l hl).2⟩

/-- Only one-step generation is needed. There is no assumption about a DFS
    result in this interface. -/
def Generates (anchor : α → Prop) (next : List α → List α) : Prop :=
  ∀ p x, Clean width edge entries apart (p ++ [x]) →
    (p = [] → anchor x ∧ width x = 7) → x ∈ next p

theorem root_route {anchor : α → Prop} {next : List α → List α}
    (gen : Generates width edge entries apart anchor next)
    {x : α} {t : List α} (hx : anchor x) (w : width x = 7)
    (cl : Clean width edge entries apart (x :: t)) :
    Route next [] (x :: t) := by
  intro l z r e
  rw [List.nil_append]
  apply gen
  · apply clean_interval width edge entries apart (a := []) (b := r)
    simpa [e] using cl
  · intro el
    subst l
    simp at e
    exact e.1 ▸ And.intro hx w

/-- Positive credit and the residual hole allowance justify the lower
    endpoint on the permitted length range, including equality at zero. -/
theorem length_cut (z a b k rem : Int) (hb : 0 < b) (hk : 1 ≤ k)
    (credit : 0 < z + a - b * (7-k)) (spare : 7-k ≤ rem) :
    max 1 (7 - min rem ((z+a-1)/b)) ≤ k := by
  have h : 7-k ≤ (z+a-1)/b := by
    rw [Int.le_ediv_iff_mul_le hb,Int.mul_comm]
    omega
  omega

#print axioms clean_interval
#print axioms root_route
#print axioms length_cut
end IntervalBound.Traversal
