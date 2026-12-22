import EngineLaw
import Guide

/-! The early exit in 'each' is justified by the order of the actual
    lists. The unrestricted menu has one entry for every pair. -/
namespace Replay8
open Guide
variable {l : List Arc} {e : Arc} {z n : Nat}

theorem ordered_lower (h : ordered n l = true) (mem : e ∈ l) : n ≤ e.need := by
  induction l generalizing n with
  | nil => contradiction
  | cons a t ih =>
    simp only [ordered,Bool.and_eq_true,Nat.ble_eq] at h
    rcases List.mem_cons.mp mem with rfl|hs
    · exact h.1
    · exact Nat.le_trans h.1 (ih h.2 hs)

theorem available (h : ordered n l = true) (mem : e ∈ l) (ok : e.need ≤ z) :
    e ∈ active z l := by
  induction l generalizing n with
  | nil => contradiction
  | cons a t ih =>
    simp only [ordered,Bool.and_eq_true,Nat.ble_eq] at h
    have lo : a.need ≤ z := by
      rcases List.mem_cons.mp mem with rfl|hs
      · exact ok
      · exact Nat.le_trans (ordered_lower h.2 hs) ok
    rw [active,List.takeWhile_cons,if_pos (decide_eq_true lo)]
    rcases List.mem_cons.mp mem with rfl|hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h.2 hs)

theorem sorted_free (a b : Nat) : ordered 0 (choices (freeMenu a b) 0) = true := by
  simp [choices,freeMenu,List.range_succ,ordered,Nat.ble_eq]
  all_goals omega

theorem free_arc {a b h k : Nat} (hk : k < 5) (hh : h < 7) (live : 0 < z+a-b*h) :
    (⟨7*k+h,0,1+b*h-a⟩ : Arc) ∈ active z (choices (freeMenu a b) 0) := by
  refine available (sorted_free a b) ?_ (by dsimp; omega)
  change (⟨7*k+h,0,1+b*h-a⟩ : Arc) ∈ (List.range 7).flatMap fun i =>
    (List.range 5).map fun j => (⟨7*j+i,0,1+b*i-a⟩ : Arc)
  exact List.mem_flatMap.mpr ⟨h,List.mem_range.mpr hh,
    List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩

#print axioms available
#print axioms free_arc
end Replay8
