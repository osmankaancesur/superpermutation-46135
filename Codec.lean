import Layer

/-! The packing has an exact left inverse on legal words. The decoder
    is used both for rejection witnesses and to resume a job. -/
namespace Cut40
variable {w : Word} {k p z m : Nat}

theorem unpack_aux (t : Nat) (h : ∀ i ∈ w, i < 16) :
    unpack w.length (digits w + 16^w.length * t) = w ∧
    (digits w + 16^w.length * t) / 16^w.length = t := by
  induction w with
  | nil => simp [unpack,digits]
  | cons a u ih =>
    have lt := h a List.mem_cons_self
    have e := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    simp only [List.length_cons,digits,unpack]
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.add_assoc,← Nat.left_distrib,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt lt,Nat.zero_add,e.1,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt lt,Nat.zero_add,e.2]
    exact ⟨rfl,rfl⟩

theorem fields (p : Nat) (h : ∀ i ∈ w, i < 16) (n : w.length = 8) (lt : k < 16) :
    width (push p w k) = k ∧ word (push p w k) = w ∧ dropRow (push p w k) = p := by
  have e := unpack_aux p h
  rw [n,show (16:Nat)^8 = 4294967296 by decide] at e
  unfold width word dropRow push
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
    show (68719476736:Nat) = 16*4294967296 by decide,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt lt,Nat.zero_add]
  exact ⟨rfl,e⟩

theorem unpack_state (p : Nat) (hz : z < 256) (hm : m < 256) :
    history (state p z m) = p ∧ score (state p z m) = z ∧ low (state p z m) = m := by
  unfold history score low state
  omega

theorem shift (p d : Nat) : p >>> (36 * (d+1)) = dropRow p >>> (36*d) := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.mul_succ,Nat.add_comm,
      Nat.pow_add,← Nat.div_div_eq_div_mul]
  rfl

#print axioms fields
#print axioms unpack_state
#print axioms shift
end Cut40
