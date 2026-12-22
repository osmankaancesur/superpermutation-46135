import Sheets
import LayerSound
import Position

/-! Arithmetic used by the compact proof of endpoint bounds. -/
namespace CoverToChains.Concrete.W
open S8Blue S8Blue.Words SuperpermLowerBounds Hunter PreimageChain IntervalBound
open Cut40 (digits unpack)
abbrev vertexCode (v : Vtx 8) := digits v.val

theorem digits_append (l r : List ℕ) :
    digits (l++r) = digits l + 16^l.length * digits r := by
  induction l with
  | nil => simp [digits]
  | cons a t ih =>
    simp only [List.cons_append,digits,List.length_cons,Nat.pow_succ',ih]
    ring

theorem fits {l : List ℕ} (small : ∀ j ∈ l, j < 16) : digits l < 16^l.length := by
  induction l with
  | nil => decide
  | cons a t ih =>
    have h := ih (fun j hj => small j (List.mem_cons_of_mem _ hj))
    have top := small a List.mem_cons_self
    rw [digits,List.length_cons,Nat.pow_succ']
    omega

theorem digits_mod {l : List ℕ} (r : List ℕ) (small : ∀ j ∈ l, j < 16) :
    digits (l++r) % 16^l.length = digits l ∧
    digits (l++r) / 16^l.length = digits r := by
  have a := fits small
  rw [digits_append,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt a,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem rotation {l : List ℕ} {i : Nat} (small : ∀ j ∈ l, j < 16)
    (hi : i ≤ l.length) :
    digits (l.rotate i) = digits l / 16^i + (digits l%16^i)*16^(l.length-i) := by
  have e := digits_mod (l.drop i) (l:=l.take i)
    (fun j hj => small j (List.mem_of_mem_take hj))
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left hi] at e
  rw [List.rotate_eq_drop_append_take hi,digits_append,List.length_drop,e.1,e.2,Nat.mul_comm]

theorem rotate_ok (v : Vtx 8) {i : Nat} (h : i ≤ 8) :
    rotate (vertexCode v) i = digits (v.val.rotate i) := by
  rw [rotation (Cut.bounds _) (by rw [v.property.length]; exact h),v.property.length]
  rfl

theorem turn_ok (v : Vtx 8) {i : Nat} (h : i ≤ 7) :
    turn (vertexCode v) i = vertexCode (tau2V^[i] v) := by
  have ne : v.val ≠ [] := by intro e; have := v.property.length; simp [e] at this
  let l := v.val.dropLast
  let m := v.val.getLast ne
  have head : v.val = l ++ [m] := (List.dropLast_append_getLast ne).symm
  have len : l.length = 7 := by simp [l,v.property.length]
  have small : ∀ j ∈ l, j < 16 := by
    intro j hj
    apply Cut.bounds v
    rw [head]
    exact List.mem_append_left _ hj
  have e := digits_mod [m] small
  rw [← head,len,show (16:Nat)^7 = seven by decide] at e
  unfold vertexCode turn
  rw [e.1,e.2,tau2V_iterate_val (by decide) v l m head i,
    digits_append,List.length_rotate,rotation small (by omega),len]
  rfl

theorem inject {v w : Vtx 8} (e : vertexCode v = vertexCode w) : v = w := by
  have u := (Cut40.unpack_aux 0 (Cut.bounds v)).1
  have t := (Cut40.unpack_aux 0 (Cut.bounds w)).1
  simp only [Nat.mul_zero,Nat.add_zero,v.property.length,w.property.length] at u t
  apply Subtype.ext
  unfold vertexCode at e
  exact u.symm.trans ((congrArg (unpack 8) e).trans t)

theorem code_rot_eq {v w : Vtx 8} {i : Nat} (h : i < 8)
    (e : rotate (vertexCode v) i = vertexCode w) : ¬ apart v w := by
  rw [rotate_ok _ (by omega)] at e
  have a : (⟨v.val.rotate i,isPermWord_rotate v.property i⟩ : Vtx 8) = w := inject e
  intro no
  exact no ⟨i,congrArg Subtype.val a⟩

#print axioms rotate_ok
#print axioms turn_ok
#print axioms code_rot_eq
end CoverToChains.Concrete.W
