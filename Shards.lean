import Traversal

namespace IntervalBound.Traversal
variable {α : Type} (width : α → Nat) (next : List α → List α)
  (s : α → Int) (T : Int) (accept : List α → Bool)

def key (p : List α) : Fin 97 :=
  ⟨(p.foldl (fun z x => (11*z+width x)%65521) 0)%97, Nat.mod_lt _ (by decide)⟩

def subNext (i : Fin 97) (p : List α) : List α :=
  if p.length = 76 ∧ key width p ≠ i then [] else next p

def output (i : Fin 97) (p : List α) : Bool :=
  if p.length ≤ 76 ∧ i ≠ 0 then true else accept p

def relevant (i : Fin 97) (p : List α) : Prop :=
  76 < p.length → key width (p.take 76) = i

theorem merge {n : Nat} {p : List α} {z low : Int}
    (success : ∀ i : Fin 97, relevant width i p →
      visit (subNext width next i) s T (output accept i) n p z low = true) :
    visit next s T accept n p z low = true := by
  induction n generalizing p z low with
  | zero => rfl
  | succ n ih =>
    rw [visit,List.all_eq_true]
    intro x hx
    have step (i : Fin 97) (hi : relevant width i (p ++ [x])) :
        (if z + s x ≤ 0 then true
         else if z + s x < T then visit (subNext width next i) s T (output accept i) n
            (p ++ [x]) (z + s x) (min low (z + s x))
         else if z + s x - low < T then output accept i (p ++ [x]) else true) = true := by
      have h (e : 76 ≤ p.length) : key width (p.take 76) = i := by
        have h' := hi (by simp; omega)
        rw [List.take_append_of_le_length e] at h'
        exact h'
      have k := success i (fun e => h (by omega))
      have go : ¬ (p.length = 76 ∧ key width p ≠ i) := by
        rintro ⟨e,ne⟩
        apply ne
        simpa only [List.take_of_length_le (show p.length ≤ 76 by omega)] using h (by omega)
      rw [visit,List.all_eq_true] at k
      exact k x (by simpa [subNext,go] using hx)
    dsimp only
    by_cases pos : z + s x ≤ 0
    · simp [pos]
    by_cases below : z + s x < T
    · simp only [if_neg pos, if_pos below]
      apply ih
      intro i hi
      simpa only [if_neg pos, if_pos below] using step i hi
    by_cases short : (p ++ [x]).length ≤ 76
    · simpa [output,pos,below] using step 0 (fun h => by omega)
    · simpa only [if_neg pos,if_neg below,output,short,false_and,if_false] using step (key width ((p ++ [x]).take 76)) (fun _ => rfl)

#print axioms merge
end IntervalBound.Traversal
