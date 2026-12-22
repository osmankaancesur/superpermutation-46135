import LowerBounds.NUpper
import Tight

/-!
A covering word of length at most 46134 gives a collection of disjoint
weight-three chains with a critical interval. This is the interface with
the external finite search. The final theorem is conditional on its exclusion.
-/
namespace CoverToChains

open SuperpermLowerBounds Hunter PreimageChain IntervalBound

abbrev R := NRow 8
abbrev H := NHanging 8

noncomputable def edge (x y : R) := ew 8 x.exit y.entry
noncomputable def extra (a : H) := a.w0 + a.w1 - 4

def apart (x y : Vtx 8) := ¬ ((x : List ℕ) ~r (y : List ℕ))
def source (c : NConfig 8) := c.kernel ++ c.hanging.flatMap NHanging.rows

theorem weights (L : List R) : seams edge L = seamWeights L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b u => rw [seams,seamWeights,ih];rfl

theorem costs (L : List R) : L.length + excess edge L = rowsCost L := by
  unfold excess
  rw [weights]
  rfl

theorem src_entries (c : NConfig 8) :
    (source c).flatMap NRow.entries = c.entries := by
  simp [source,NConfig.entries,rowsEntries,List.flatMap_assoc]

theorem entry_count (L : List R) :
    blocks NRow.len L = (L.flatMap NRow.entries).length := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    have h : x.entries.length = x.len := by simp [NRow.entries]
    simp only [blocks,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,h] at ih ⊢
    rw [ih]

theorem after_last (a : R) (ha : 1 ≤ a.len) :
    tau2V a.lastEntry = tau2V^[a.len] a.entry := by
  unfold NRow.lastEntry
  rw [← Function.iterate_succ_apply' tau2V]
  congr 1
  omega

variable {c : NConfig 8}

theorem source_len (hv : c.Valid) : ∀ x ∈ source c, 1 ≤ x.len ∧ x.len ≤ 7 := by
  obtain ⟨k,h⟩ := hv.len_le (by decide)
  intro x hx
  rcases List.mem_append.mp hx with r|r
  · exact ⟨hv.kernel_len x r,k x r⟩
  · obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp r
    exact ⟨hv.hanging_len a ha x mem,h a ha x mem⟩

theorem enough (hv : c.Valid) : 5040 ≤ blocks NRow.len (source c) := by
  rw [entry_count,src_entries]
  have hall : ∀ v : Vtx 8, v ∈ lineWalk c.entries :=
    fun v => (mem_lineWalk (by decide)).mpr (hv.cover v)
  have count : Fintype.card (Vtx 8) ≤ (lineWalk c.entries).length := by
    calc
      Fintype.card (Vtx 8) = (Finset.univ : Finset (Vtx 8)).card := Finset.card_univ.symm
      _ ≤ (lineWalk c.entries).toFinset.card :=
        Finset.card_le_card (fun v _ => List.mem_toFinset.mpr (hall v))
      _ ≤ (lineWalk c.entries).length := List.toFinset_card_le _
  rw [Hunter.ProofsRecursion.card_Vtx,length_lineWalk] at count
  have hn : Nat.factorial 8 = 40320 := by decide
  omega

theorem free_ends (hv : c.Valid) (h : H) (hh : h ∈ c.hanging)
    (cost : extra h = 0) : EndBound NRow.len h.rows := by
  have h₀ := hv.w0_ge h hh
  have h₁ := hv.w1_ge h hh
  unfold extra at cost
  have last (a : R) (e : h.rows.getLast? = some a) (ha : a ∈ h.rows) :
      a.len ≤ 6 := by
    have l := hv.hanging_len h hh a ha
    have u := (hv.len_le (by decide)).2 h hh a ha
    have hnot := (hv.w0_two (by decide) hh e (by omega)).2
    by_contra bad
    have h7 : a.len = 7 := by omega
    rw [after_last a l,h7] at hnot
    have p : tau2V^[7] a.entry = a.entry := tau2V_period (k:=8) (by decide) _
    rw [p] at hnot
    apply hnot
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨h, hh, List.mem_flatMap.mpr ⟨a,ha,a.entry_mem l⟩⟩)
  constructor
  · intro a s
    exact last a (by rw [s]; rfl) (by simp [s])
  · intro a b middle s
    have eb : h.rows.getLast? = some b := List.getLast?_eq_some_iff.mpr ⟨a :: middle,s⟩
    have ea : h.rows.head? = some a := by rw [s];rfl
    have hb : b ∈ h.rows := by simp [s]
    have l := hv.hanging_len h hh b hb
    have u := last b eb hb
    have rel := (hv.free_attachment (by decide) hh eb ea (by omega) (by omega)).2.1
    rw [after_last b l] at rel
    -- If the two arcs overlap, the first row contains the last row's entry.
    by_contra bad
    have j : 6 - b.len < a.len := by omega
    have y : tau2V^[6-b.len] a.entry = b.entry := by
      rw [rel, ← Function.iterate_succ_apply' tau2V, ← Function.iterate_add_apply]
      have e : 6 - b.len + (b.len + 1) = 7 := by omega
      rw [e]
      exact tau2V_period (k:=8) (by decide) _
    have mem : b.entry ∈ a.entries :=
      List.mem_map.mpr ⟨_,List.mem_range.mpr j,y⟩
    have pair := hv.distinct
    rw [NConfig.entries,List.pairwise_append] at pair
    have ph := pair.2.1
    rw [List.pairwise_flatMap] at ph
    have pr := ph.1 h hh
    rw [s,rowsEntries,List.flatMap_cons,List.flatMap_append,List.pairwise_append] at pr
    exact pr.2.2 b.entry mem b.entry
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,by simp,b.entry_mem l⟩))
      (List.IsRotated.refl _)

def Required (F : List (List R)) : Prop :=
  (rowsEntries F.flatten).Pairwise apart ∧
  Admissible NRow.len edge F ∧
  ∃ x ∈ F, ∃ a y b, x = a ++ y ++ b ∧ FirstHit 72 (y.map (rowScore NRow.len))

theorem obtain_family (hv : c.Valid) (hc : c.cost ≤ 769) : ∃ F, Required F := by
  have hcost : c.kernel.length + excess edge c.kernel +
      (c.hanging.map fun a => a.rows.length + excess edge a.rows + extra a).sum ≤ 769 := by
    simp only [costs]
    exact hc
  obtain ⟨F,sub,ok,hit⟩ := extract NRow.len edge NHanging.rows extra
    c.kernel c.hanging
    (by rw [weights]; exact hv.kernel_seams)
    (fun a ha => by rw [weights];exact hv.hanging_seams a ha)
    (free_ends hv) (source_len hv) (enough hv) hcost
  refine ⟨F,?_,ok,hit⟩
  apply preserve_pairwise NRow.entries sub
  change ((source c).flatMap NRow.entries).Pairwise apart
  rw [src_entries]
  exact hv.distinct

theorem covers_conditional (exclusion : ∀ F, ¬ Required F)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) :
    46135 ≤ word.length := by
  have h : hpv 8 + 49 + 1 ≤ word.length := by
    apply covers_length_gt_of_no_stdConfig (by decide) 49 _ word covers
    intro a ha bound
    obtain ⟨F,hF⟩ := obtain_family ha bound
    exact exclusion F hF
  exact h

#print axioms free_ends
#print axioms obtain_family
#print axioms covers_conditional


/-- All the residual and root computations are external. In particular,
the checker must work for all relabellings of the first block. -/
def FiniteCheck : Prop :=
  ∀ F : List (List R), (rowsEntries F.flatten).Pairwise apart →
    Simple edge F → (∀ x ∈ F.flatten, 1 ≤ x.len ∧ x.len ≤ 7) →
    holes NRow.len F.flatten ≤ 343 → AllRoots NRow.len F 65

theorem lower (tests : FiniteCheck) (word : List (Fin 8))
    (covers : SuperpermutationBounds.Covers word) : 46135 ≤ word.length := by
  apply covers_conditional _ word covers
  intro F h
  obtain ⟨d,a,_⟩ := h
  exact exclusion_of_certificates NRow.len a (by decide)
    (tests F d a.good a.lengths a.spare)

theorem short_end (hv : c.Valid) (h : H) (hh : h ∈ c.hanging)
    (cost : extra h = 1) : ShortEnd NRow.len h.rows := by
  have h₀ := hv.w0_ge h hh
  have h₁ := hv.w1_ge h hh
  have nn := hv.hanging_ne h hh
  unfold extra at cost
  by_cases z : h.w0 = 2
  · obtain ⟨a,t,e⟩ : ∃ a t, h.rows = t ++ [a] := by
      have m := List.reverse_reverse h.rows
      cases eq : h.rows.reverse with
      | nil => rw [eq] at m; exact (nn m.symm).elim
      | cons y v => rw [eq,List.reverse_cons] at m; exact ⟨y,v.reverse,m.symm⟩
    refine ⟨a,t,?_,Or.inr e⟩
    have u : a ∈ h.rows := by simp [e]
    have b := hv.hanging_len h hh a u
    have hi := (hv.len_le (by decide)).2 h hh a u
    have last : h.rows.getLast? = some a := by simp [e]
    have avoid := (hv.w0_two (by decide) hh last z).2
    by_contra ge
    have q : a.len = 7 := by omega
    rw [after_last a b,q] at avoid
    have rep : tau2V^[7] a.entry = a.entry := tau2V_period (k:=8) (by decide) _
    rw [rep] at avoid
    exact avoid (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨h,hh,List.mem_flatMap.mpr ⟨a,u,a.entry_mem b⟩⟩))
  · have z' : h.w1 = 2 := by omega
    cases e : h.rows with
    | nil => exact (nn e).elim
    | cons a t =>
      refine ⟨a,t,?_,Or.inl rfl⟩
      have u : a ∈ h.rows := by simp [e]
      have first : h.rows.head? = some a := by rw [e]; rfl
      have step : a.entry = tau2V (sigma h.slot) := by
        rw [hv.w1_two (by decide) hh first z',tau2V,sigmaInv_sigma (by decide)]
      by_contra ge
      have reach : tau2V^[6] a.entry = sigma h.slot := by
        rw [step,← Function.iterate_succ_apply tau2V]
        exact tau2V_period (k:=8) (by decide) _
      have mem : sigma h.slot ∈ a.entries :=
        List.mem_map.mpr ⟨6,List.mem_range.mpr (by omega),reach⟩
      exact hv.slot h hh (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨h,hh,List.mem_flatMap.mpr ⟨a,u,mem⟩⟩))

def Restricted (c : NConfig 8) : Prop :=
  c.cost = 770 ∧ c.hanging.length ≤ 11 ∧ (∀ t ∈ seamWeights c.kernel, t ≤ 4) ∧
    ∀ h ∈ c.hanging, h.w0 + h.w1 ≤ 5 ∧ ∀ t ∈ seamWeights h.rows, t ≤ 4

theorem at_next (tests : FiniteCheck) (hv : c.Valid) (hc : c.cost ≤ 770) :
    Restricted c := by
  have hcost : c.kernel.length + excess edge c.kernel +
      (c.hanging.map fun a => a.rows.length + excess edge a.rows + extra a).sum ≤ 770 := by
    simp only [costs]
    exact hc
  have klo : ∀ z ∈ seams edge c.kernel, 3 ≤ z := by
    rw [weights]; exact hv.kernel_seams
  have hlo : ∀ h ∈ c.hanging, ∀ z ∈ seams edge h.rows, 3 ≤ z := by
    intro h hh; rw [weights]; exact hv.hanging_seams h hh
  have distinct (F : List (List R)) (sub : F.flatten.Sublist (source c)) :
      (rowsEntries F.flatten).Pairwise apart := by
    apply preserve_pairwise NRow.entries sub
    rw [src_entries]
    exact hv.distinct
  obtain ⟨eq,kt,ht⟩ := tight_cost NRow.len edge NHanging.rows extra c.kernel c.hanging
    klo hlo (free_ends hv) (source_len hv) (enough hv) hcost (fun F sub a =>
      tests F (distinct F sub) a.good a.lengths a.spare)
  obtain ⟨F,cut,ns⟩ := saving_cut NRow.len edge NHanging.rows extra c.kernel c.hanging
    klo hv.hanging_ne hlo (free_ends hv) (short_end hv) hcost
  have few := few_branches NRow.len edge cut (enough hv) (source_len hv) ns
    (fun a => tests F (distinct F cut.sub) a.links a.sizes a.holes_le)
  rw [weights] at kt
  refine ⟨?_,few,kt,?_⟩
  · simp only [costs] at eq
    exact eq
  · intro h hh
    obtain ⟨a,b⟩ := ht h hh
    unfold extra at a
    rw [weights] at b
    exact ⟨by omega,b⟩

theorem equality_case (tests : FiniteCheck) (word : List (Fin 8))
    (covers : SuperpermutationBounds.Covers word) (eq : word.length = 46135) :
    ∃ c : NConfig 8, c.Valid ∧ Restricted c := by
  obtain ⟨c,v,b⟩ := exists_stdConfig_of_covers (by decide) covers
  have k : hpv 8 = 46085 := by decide
  have j : Nat.factorial (8-2) = 720 := by decide
  rw [k,j,eq] at b
  exact ⟨c,v,at_next tests v (by omega)⟩

#print axioms lower
#print axioms short_end
#print axioms at_next
#print axioms equality_case
end CoverToChains
