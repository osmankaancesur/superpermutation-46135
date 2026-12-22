import Strength

/-!
An obstruction at the next length. Charge one unit of unused budget
per hanging component. A one-unit attachment can be trimmed on the
side with an overlap of length six. The geometric statement is supplied
separately. No nonempty hypothesis is needed on the kernel.
-/

namespace IntervalBound
variable {α : Type} (width : α → Nat) (w : α → α → Nat)

def ShortEnd (L : List α) : Prop :=
  ∃ x u, width x ≤ 6 ∧ (L = x :: u ∨ L = u ++ [x])

theorem saving_piece {A R : List α} {b : Nat} (sub : R.Sublist A)
    (lo : ∀ z ∈ seams w R, 3 ≤ z)
    (room : R.length + excess w R + 2 ≤ b)
    (gap : blocks width A ≤ blocks width R + 6) :
    ∃ F, Cut width w A b F ∧ useCount F + 1 ≤ b := by
  obtain ⟨F,h,g,p⟩ := partition w R lo
  have u : useCount F + 1 ≤ b := by unfold useCount; rw [h]; omega
  exact ⟨F,⟨by rw [h]; exact sub,g,by omega,by rw [h]; omega⟩,u⟩

theorem save_attachment (L : List α) (e : Nat)
    (ne : L ≠ []) (lo : ∀ z ∈ seams w L, 3 ≤ z)
    (free : e = 0 → EndBound width L)
    (one : e = 1 → ShortEnd width L) :
    ∃ F, Cut width w L (L.length + excess w L + e) F ∧
         useCount F + 1 ≤ L.length + excess w L + e := by
  by_cases h : e = 0
  · have g := free h
    cases L with
    | nil => exact (ne rfl).elim
    | cons x rest =>
      by_cases emp : rest = []
      · subst rest
        have u := g.1 _ rfl
        have b : 1 ≤ [x].length + excess w [x] + e := by simp; omega
        refine ⟨[],⟨by simp,by simp [Simple],by simp [useCount],?_⟩,by simpa [useCount] using b⟩
        simp only [blocks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          List.flatten_nil,useCount,List.length_nil]
        omega
      have split : ∃ t y, rest = t ++ [y] := by
        have m := List.reverse_reverse rest
        cases z : rest.reverse with
        | nil => rw [z] at m; exact (emp m.symm).elim
        | cons y v => rw [z,List.reverse_cons] at m; exact ⟨v.reverse,y,m.symm⟩
      obtain ⟨t,y,rfl⟩ := split
      have su := (seams_end w y t).trans (seams_tail w x (t ++ [y]))
      have ht : ∀ m ∈ seams w t, 3 ≤ m := fun m hm => lo m (su.subset hm)
      have ex : excess w t ≤ excess w (x :: (t ++ [y])) := excess_sub su
      refine saving_piece width w ((List.sublist_append_left t [y]).cons x) ht ?_ ?_
      · simp only [List.length_cons,List.length_append,List.length_nil]; omega
      · have b := g.2 x y t rfl
        have z : blocks width (x :: (t ++ [y])) =
            width x + (blocks width t + width y) := by simp [blocks]
        omega
  by_cases h1 : e = 1
  · obtain ⟨x,t,small,eq | eq⟩ := one h1
    · subst L
      have su := seams_tail w x t
      have ex : excess w t ≤ excess w (x :: t) := excess_sub su
      refine saving_piece width w ((List.Sublist.refl t).cons x)
        (fun m hm => lo m (su.subset hm)) ?_ ?_
      · rw [List.length_cons]; omega
      · simp only [blocks,List.map_cons,List.sum_cons]; omega
    · subst L
      have su := seams_end w x t
      have ex : excess w t ≤ excess w (t ++ [x]) := excess_sub su
      refine saving_piece width w (List.sublist_append_left t [x])
        (fun m hm => lo m (su.subset hm)) ?_ ?_
      · simp only [List.length_append,List.length_cons,List.length_nil]; omega
      · rw [blocks_add]
        have r : blocks width [x] = width x := by simp [blocks]
        omega
  exact saving_piece width w (List.Sublist.refl L) lo (by omega) (by omega)

theorem add_use (F G : List (List α)) :
    useCount (F ++ G) = useCount F + useCount G := by
  simp only [useCount,List.flatten_append,List.length_append]
  omega

theorem save_many {β : Type} (rows : β → List α) (price : β → Nat)
    (H : List β) (c : ∀ z ∈ H, ∃ F, Cut width w (rows z) (price z) F ∧
        useCount F + 1 ≤ price z) :
    ∃ F, Cut width w (H.flatMap rows) (H.map price).sum F ∧
      useCount F + H.length ≤ (H.map price).sum := by
  induction H with
  | nil =>
    exact ⟨[],⟨by simp, by simp [Simple],by simp [useCount],by simp [blocks,useCount]⟩,
      by simp [useCount]⟩
  | cons x t ih =>
    obtain ⟨F,h,p⟩ := c x (by simp)
    obtain ⟨G,g,q⟩ := ih (fun z hz => c z (by simp [hz]))
    refine ⟨F ++ G, by simpa using combine width w h g,?_⟩
    rw [add_use]
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem saving_cut {β : Type} (rows : β → List α) (extra : β → Nat)
    (K : List α) (H : List β)
    (klo : ∀ z ∈ seams w K, 3 ≤ z)
    (hne : ∀ a ∈ H, rows a ≠ [])
    (hlo : ∀ a ∈ H, ∀ z ∈ seams w (rows a), 3 ≤ z)
    (geo : ∀ a ∈ H, extra a = 0 → EndBound width (rows a))
    (short : ∀ a ∈ H, extra a = 1 → ShortEnd width (rows a))
    (cost : K.length + excess w K +
        (H.map fun a => (rows a).length + excess w (rows a) + extra a).sum ≤ 770) :
    ∃ F, Cut width w (K ++ H.flatMap rows) 771 F ∧ useCount F + H.length ≤ 771 := by
  let price := fun a => (rows a).length + excess w (rows a) + extra a
  obtain ⟨F,h⟩ := paid width w K klo (K.length + excess w K + 1) (by omega)
  obtain ⟨G,g,s⟩ := save_many width w rows price H
    (fun a ha => save_attachment width w (rows a) (extra a) (hne a ha) (hlo a ha)
       (geo a ha) (short a ha))
  have j := combine width w h g
  have small : K.length + excess w K + (H.map price).sum ≤ 770 := cost
  have e := h.le
  have v := j.value
  refine ⟨F ++ G,⟨j.sub,j.links,?_,?_⟩,?_⟩
  · have := j.le; omega
  · omega
  · rw [add_use]; omega

theorem few_branches {L : List α} {F : List (List α)} {n : Nat}
    (cut : Cut width w L 771 F) (size : 5040 ≤ blocks width L)
    (len : ∀ x ∈ L, 1 ≤ width x ∧ width x ≤ 7)
    (saved : useCount F + n ≤ 771)
    (proof : Endpoints width w F 65 → AllRoots width F 65) :
    n ≤ 11 := by
  let s := 771 - useCount F
  let t := 6*s + blocks width F.flatten - blocks width L
  have e := cut.value
  have a : s + useCount F = 771 := by unfold s; omega
  have b : t + blocks width L = 6*s + blocks width F.flatten := by unfold t; omega
  have q := next_obstruction width w cut size len a b (by decide) (by decide) proof
  omega

end IntervalBound

#print axioms IntervalBound.save_attachment
#print axioms IntervalBound.saving_cut
#print axioms IntervalBound.few_branches
