import Walk

/-! A certificate may remove a depth-40 job only by closing its whole
    positive-score continuation tree under the inclusive cap of 71.
    The minimum prefix score is irrelevant for a proof of no crossing. -/
namespace Cut40.Tail
open S8Blue.Walk S8Blue.Words

def env : Context := ⟨5,11,71,false,[]⟩

def initial (q : Nat) : State :=
  let p := history q
  ⟨S8Blue.Words.turn (p / 16 % wbase) (width p - 1), p, score q⟩

structure Thin (src dst : List Nat) : Prop where
  cover : ∀ q ∈ src, q ∈ dst ∨ Safe env (initial q)

namespace Thin
variable {u v a b : List Nat} {q : Nat}

theorem nil : Thin [] [] := ⟨by simp⟩

theorem keep (rest : Thin u v) : Thin (q::u) (q::v) := by
  constructor
  intro t ht
  rcases List.mem_cons.mp ht with rfl|h
  · exact .inl List.mem_cons_self
  exact (rest.cover _ h).imp_left (List.mem_cons_of_mem _)

theorem drop (done : Safe env (initial q)) (rest : Thin u v) : Thin (q::u) v := by
  constructor
  intro t ht
  rcases List.mem_cons.mp ht with rfl|h
  · exact .inr done
  exact rest.cover _ h

theorem link (p : Thin u v) (r : Thin a b) : Thin (u++a) (v++b) := by
  constructor
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact (p.cover _ h).imp_left (List.mem_append_left _)
  exact (r.cover _ h).imp_left (List.mem_append_right _)
end Thin

#print axioms Thin.link
#print axioms Thin.drop
end Cut40.Tail
