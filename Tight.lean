import Branches

/-!
Truncating a seam price at one and an attachment price at one does
not change the set of zero-price local moves. The 769-unit exclusion
therefore rules out wasting even one unit at a budget of 770.
-/
namespace IntervalBound
variable {α β : Type} (width : α → Nat) (w : α → α → Nat)

def truncW (a b : α) := min (w a b) 4

theorem seam_map (A : List α) : seams (truncW w) A = (seams w A).map (fun t => min t 4) := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y u => rw [seams,seams,List.map_cons,ih]; rfl

theorem lower_map (A : List α) (lo : ∀ z ∈ seams w A, 3 ≤ z) :
    ∀ z ∈ seams (truncW w) A, 3 ≤ z := by
  rw [seam_map]
  intro z hz
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp hz
  have := lo x h
  omega

theorem exact_seams {F : List (List α)} (h : Simple (truncW w) F) : Simple w F := by
  intro a ha
  obtain ⟨ne,eq⟩ := h a ha
  rw [seam_map] at eq
  refine ⟨ne,?_⟩
  intro x hx
  have := eq (min x 4) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  omega

theorem total_mono (p q : β → Nat) (le : ∀ i, p i ≤ q i) (H : List β) :
    (H.map p).sum ≤ (H.map q).sum ∧
      ((H.map p).sum = (H.map q).sum → ∀ i ∈ H, p i = q i) := by
  induction H with
  | nil => simp
  | cons x t ih =>
    have a := le x
    obtain ⟨b,c⟩ := ih
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro eq i hi
    rcases List.mem_cons.mp hi with rfl|v
    · omega
    · exact c (by omega) i v

theorem trim_price (A : List α) :
    excess (truncW w) A ≤ excess w A ∧
    (excess (truncW w) A = excess w A → ∀ i ∈ seams w A, i ≤ 4) := by
  have m := total_mono (fun x : Nat => min x 4 - 3) (fun x => x-3)
    (fun i => by omega) (seams w A)
  unfold excess
  rw [seam_map,List.map_map]
  refine ⟨m.1,?_⟩
  intro eq i hi
  have := m.2 eq i hi
  omega

theorem tight_cost (rows : β → List α) (extra : β → Nat)
    (K : List α) (H : List β)
    (klo : ∀ z ∈ seams w K, 3 ≤ z)
    (hlo : ∀ a ∈ H, ∀ z ∈ seams w (rows a), 3 ≤ z)
    (geo : ∀ a ∈ H, extra a = 0 → EndBound width (rows a))
    (lens : ∀ x ∈ K ++ H.flatMap rows, 1 ≤ width x ∧ width x ≤ 7)
    (size : 5040 ≤ blocks width (K ++ H.flatMap rows))
    (cost : K.length + excess w K +
        (H.map fun a => (rows a).length + excess w (rows a) + extra a).sum ≤ 770)
    (finite : ∀ F : List (List α), F.flatten.Sublist (K ++ H.flatMap rows) →
      Admissible width w F → AllRoots width F 65) :
    K.length + excess w K +
       (H.map fun a => (rows a).length + excess w (rows a) + extra a).sum = 770 ∧
    (∀ z ∈ seams w K, z ≤ 4) ∧
    ∀ a ∈ H, extra a ≤ 1 ∧ (∀ z ∈ seams w (rows a), z ≤ 4) := by
  let p := fun a => (rows a).length + excess (truncW w) (rows a) + min (extra a) 1
  let q := fun a => (rows a).length + excess w (rows a) + extra a
  have cmp := total_mono p q (fun a => by
    have := (trim_price w (rows a)).1
    unfold p q
    omega) H
  have cheap : 770 ≤ K.length + excess (truncW w) K + (H.map p).sum := by
    apply Classical.byContradiction
    intro h
    obtain ⟨F,sub,adm,_⟩ := extract width (truncW w) rows (fun a => min (extra a) 1) K H
      (lower_map w K klo) (fun a ha => lower_map w _ (hlo a ha))
      (fun a ha e => geo a ha (by omega)) lens size (show
        K.length + excess (truncW w) K + (H.map p).sum ≤ 769 by omega)
    have f : Admissible width w F := ⟨exact_seams w adm.good,adm.lengths,adm.value,
      adm.space,adm.spare⟩
    exact exclusion_of_certificates width f (by decide) (finite F sub f)
  have total : K.length + excess w K + (H.map q).sum ≤ 770 := cost
  have u := (trim_price w K).1
  have v := cmp.1
  have eq : K.length + excess w K + (H.map q).sum = 770 := by omega
  refine ⟨eq,(trim_price w K).2 (by omega),?_⟩
  intro a ha
  have y := cmp.2 (by omega) a ha
  have g := (trim_price w (rows a)).1
  unfold p q at y
  exact ⟨by omega,(trim_price w (rows a)).2 (by omega)⟩

end IntervalBound
#print axioms IntervalBound.tight_cost
