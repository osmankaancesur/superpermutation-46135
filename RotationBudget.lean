import GapOnly

/-! The reverse traversal reserves 5040 rows. A legal path has at
    most 5040 blocks, since all eight rotations of every block are
    distinct linear permutations and different blocks never share one. -/
namespace CoverToChains.Concrete.Backward
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal

def rot (v : Vtx 8) (i : Fin 8) : Vtx 8 :=
  ⟨v.val.rotate i.val, isPermWord_rotate v.property _⟩

def orbit (v : Vtx 8) := (List.finRange 8).map (rot v)

theorem injective (v : Vtx 8) : Function.Injective (rot v) := by
  intro i j eq
  have a : v.val.rotate (i:ℕ) = v.val.rotate (j:ℕ) := congrArg Subtype.val eq
  have ne : v.val ≠ [] := by intro e; have := v.property.length; simp [e] at this
  have b := (v.property.1.rotate_congr_iff.mp a).resolve_right ne
  rw [v.property.length,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at b
  exact Fin.ext b

theorem spread {L : List (Vtx 8)} (h : L.Pairwise apart) :
    (L.flatMap orbit).Nodup ∧ (L.flatMap orbit).length = 8*L.length := by
  induction L with
  | nil => simp
  | cons v L ih =>
    obtain ⟨fresh,rest⟩ := List.pairwise_cons.mp h
    obtain ⟨nd,len⟩ := ih rest
    have one : (orbit v).Nodup := (List.nodup_finRange 8).map (injective v)
    rw [List.flatMap_cons,List.nodup_append,List.length_append,len]
    refine ⟨⟨one,nd,?_⟩,by simp [orbit,Nat.mul_add,Nat.add_comm]⟩
    intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    have a : v.val ~r (rot v i).val := ⟨i.val,rfl⟩
    have b : u.val ~r (rot u j).val := ⟨j.val,rfl⟩
    rw [eq] at a
    exact fresh u hu (a.trans b.symm)

theorem block_bound {L : List (Vtx 8)} (h : L.Pairwise apart) : L.length ≤ 5040 := by
  classical
  obtain ⟨nd,len⟩ := spread h
  have le : (L.flatMap orbit).length ≤ Fintype.card (Vtx 8) := by
    rw [← List.toFinset_card_of_nodup nd]
    exact Finset.card_le_univ _
  rw [Hunter.ProofsRecursion.card_Vtx,show Nat.factorial 8 = 40320 by decide,len] at le
  omega

theorem path_bound {p : Path} (cl : Clean NRow.len edge NRow.entries apart p) :
    p.length ≤ 5040 := by
  have le : (rowsEntries p).length ≤ 5040 := block_bound cl.disjoint
  have aux (t : Path) (h : Cut.Sizes t) : t.length ≤ blocks NRow.len t := by
    induction t with
    | nil => simp [blocks]
    | cons x t ih =>
      have a := h _ List.mem_cons_self
      have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [blocks,List.map_cons,List.sum_cons,List.length_cons] at b ⊢
      omega
  have h := aux p cl.lengths
  rw [entry_count] at h
  exact h.trans le

#print axioms injective
#print axioms spread
#print axioms path_bound
end CoverToChains.Concrete.Backward
