import Shards
import Residual

/-! A checker may generate extra paths. Both universal tests are
    monotone when restricting the set of generated next rows. -/
namespace IntervalBound.Traversal
variable {α : Type} {spec prog : List α → List α}
  (sub : ∀ p a, a ∈ spec p → a ∈ prog p)
  {score : α → Int} {T : Int} {accept : List α → Bool}
include sub

theorem visit_mono {n : Nat} {p : List α} {z low : Int}
    (ok : visit prog score T accept n p z low = true) :
    visit spec score T accept n p z low = true := by
  induction n generalizing p z low with
  | zero => rfl
  | succ n ih =>
    rw [visit,List.all_eq_true] at ok ⊢
    intro x hx
    have h := ok x (sub _ _ hx)
    dsimp only at h ⊢
    split at h <;> rename_i e <;> simp only [e,if_false,if_true] at h ⊢
    split at h <;> rename_i d <;> simp only [d,if_false,if_true] at h ⊢
    · exact ih h
    · exact h

theorem cap_mono {n : Nat} {p : List α} {z : Int} {skip : Option Int}
    (ok : cap prog score T skip n p z = true) :
    cap spec score T skip n p z = true := by
  induction n generalizing p z with
  | zero => rfl
  | succ n ih =>
    rw [cap,List.all_eq_true] at ok ⊢
    intro x hx
    have h := ok x (sub _ _ hx)
    dsimp only at h ⊢
    split at h <;> rename_i e <;> simp only [e,if_false,if_true,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,ih h.2⟩

#print axioms visit_mono
#print axioms cap_mono
end IntervalBound.Traversal
