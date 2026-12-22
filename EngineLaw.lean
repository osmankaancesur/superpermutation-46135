import BoardLaw
import FastTable

/-! A successful numeric scan leaves the caller's board unchanged.
    Every active non-colliding option was passed to its continuation.
    None of the results assumes that the menu checks are exhaustive. -/
namespace Replay8

theorem mem_next {xs : List Nat} {w : Nat} {u : Allowed} :
    xs ∈ nextAllowed u w ↔ w::xs ∈ u := by
  cases u with
  | nil => simp [nextAllowed]
  | cons y ys =>
    unfold nextAllowed
    simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,follow,List.mem_filterMap]
    constructor
    · rintro ⟨z,hz,h⟩
      cases z with
      | nil => contradiction
      | cons t ts =>
        simp only at h
        split at h
        · next ht =>
          have e := eq_of_beq ht
          cases e
          cases h
          exact hz
        · contradiction
    · intro h
      exact ⟨w::xs,h,by simp⟩

theorem mem_tails {xs ys : List Nat} {u : Allowed} :
    xs ∈ tails ys u ↔ ys ++ xs ∈ u := by
  induction ys generalizing u with
  | nil => simp [tails]
  | cons a l ih =>
    change xs ∈ tails l (nextAllowed u a) ↔ _
    rw [ih,mem_next,List.cons_append]

def active (z : Nat) (l : List Arc) := l.takeWhile (fun e => decide (e.need ≤ z))

def Returns (f : Cell → Nat → ByteArray → ByteArray) : Prop :=
  ∀ c q s, collides s c = false → pass (f c q s) = true → f c q s = s

theorem passed_iff (s : ByteArray) : pass s = true ↔ ¬(s.size == 0) = true := by
  simp only [pass,bne_iff_ne,beq_iff_eq,ne_eq]

theorem each_ok {t : Bank} {base z : Nat} {f : Cell → Nat → ByteArray → ByteArray}
    {l : List Arc} {s : ByteArray} (returns : Returns f)
    (yes : pass (each t base z f l s) = true) :
    each t base z f l s = s ∧
    ∀ e ∈ active z l, ∀ c, t[base+e.slot]? = some c →
      collides s c = false → pass (f c e.q s) = true := by
  induction l with
  | nil => simp [each,active]
  | cons e l ih =>
    rw [each] at yes ⊢
    by_cases skip : z < e.need
    · simp [skip, active, Nat.not_le.mpr skip]
    rw [if_neg skip] at yes ⊢
    have inc : active z (e::l) = e :: active z l := by
      simp only [active,List.takeWhile_cons,decide_eq_true_eq,if_pos (Nat.le_of_not_gt skip)]
    rw [inc]
    split at yes
    · next h =>
      rw [dif_pos h]
      let a := t[base+e.slot]
      have at_a : t[base+e.slot]? = some a := Array.getElem?_eq_getElem h
      have step : each t base z f (e::l) s = each t base z f l s ∧
          (collides s a = false → pass (f a e.q s) = true) := by
        rw [each,if_neg skip,dif_pos h]
        dsimp only at yes ⊢
        cases bad : collides s t[base+e.slot] with
        | true => simp [a]
        | false =>
          simp only [bad,Bool.false_eq_true,if_false] at yes ⊢
          split at yes
          · next reject => exact False.elim ((passed_iff _).mp yes reject)
          · next good =>
            have ok : pass (f a e.q s) = true := by
              exact (passed_iff _).mpr good
            have clear := returns a e.q s bad ok
            simp only [a] at clear ok
            rw [if_neg good,clear]
            rw [clear] at ok
            exact ⟨rfl,fun _ => ok⟩
      rw [each,if_neg skip,dif_pos h] at step
      rw [step.1] at yes ⊢
      obtain ⟨rest,go⟩ := ih yes
      refine ⟨rest,?_⟩
      intro d hd c loc free
      rcases List.mem_cons.mp hd with rfl|mem
      · rw [← Option.some.inj (at_a.symm.trans loc)] at free ⊢
        exact step.2 free
      · exact go d mem c loc free
    · contradiction

variable {t : Bank} {m : Menu} {a b G n i q z low : Nat} {u : Allowed} {s : ByteArray}

def branch (t : Bank) (m : Menu) (a b G n : Nat) (u : Allowed) (z low : Nat)
    (c : Cell) (q' : Nat) (s : ByteArray) :=
  let v := z+a-b*c.loss
  if v == 0 then s
  else if G < v then
    if v ≤ G+low then
      if (nextAllowed u c.tag).contains [] then s else ByteArray.empty
    else s
  else
    let r := dfs t m a b G n c.dest q' (nextAllowed u c.tag) v (min v low) (write s c 1)
    write r c 0

theorem dfs_step : dfs t m a b G (n+1) i q u z low s =
    each t (35*i) z (branch t m a b G n u z low) (choices m q) s := by
  rw [dfs]
  rfl

private theorem returns_of (ih : ∀ {i q u z low s},
    pass (dfs t m a b G n i q u z low s) = true → dfs t m a b G n i q u z low s = s) : Returns (branch t m a b G n u z low) := by
  intro c q r free ok
  simp only [branch] at ok ⊢
  split at ok <;> rename_i w
  · rw [if_pos w]
  rw [if_neg w]
  split at ok <;> rename_i lim
  · rw [if_pos lim]
    split at ok <;> rename_i good
    · rw [if_pos good]
      split at ok <;> rename_i present
      · rw [if_pos present]
      · contradiction
    · rw [if_neg good]
  rw [if_neg lim]
  rw [pass_write] at ok
  rw [ih ok]
  exact reset free

theorem dfs_reset (h : pass (dfs t m a b G n i q u z low s) = true) :
    dfs t m a b G n i q u z low s = s := by
  induction n generalizing i q u z low s with
  | zero => rfl
  | succ n ih =>
    rw [dfs_step] at h ⊢
    exact (each_ok (returns_of ih) h).1

theorem dfs_use {e : Arc} {c : Cell} {v : Nat}
    (yes : pass (dfs t m a b G (n+1) i q u z low s) = true)
    (step : e ∈ active z (choices m q)) (at_c : t[35*i+e.slot]? = some c)
    (free : collides s c = false) (eq : v = z+a-b*c.loss) (pos : 0 < v) :
    (G < v → v ≤ G+low → [] ∈ nextAllowed u c.tag) ∧
    (v ≤ G → pass (dfs t m a b G n c.dest e.q (nextAllowed u c.tag)
      v (min v low) (write s c 1)) = true) := by
  rw [dfs_step] at yes
  have h := (each_ok (returns_of dfs_reset) yes).2 e step c at_c free
  simp only [branch,← eq,beq_iff_eq,if_neg (Nat.ne_of_gt pos)] at h
  constructor
  · intro hi lo
    rw [if_pos hi,if_pos lo] at h
    split at h
    · next mem => exact List.contains_iff_mem.mp mem
    · contradiction
  · intro lo
    rw [if_neg (Nat.not_lt.mpr lo),pass_write] at h
    exact h

theorem seeds_use {l : List Cell} {c : Cell}
    (yes : pass (seeds t m a b G u l s) = true) (mem : c ∈ l)
    (free : collides s c = false) :
    pass (dfs t m a b G 5039 c.dest 0 (nextAllowed u c.tag) a a (write s c 1)) = true := by
  induction l with
  | nil => contradiction
  | cons d rest ih =>
    rw [seeds] at yes
    cases hd : collides s d with
    | true =>
      rw [if_pos hd] at yes
      rcases List.mem_cons.mp mem with h|more
      · rw [h,hd] at free; contradiction
      · exact ih yes more
    | false =>
      simp only [hd,Bool.false_eq_true,if_false] at yes
      split at yes
      · next reject => exact False.elim ((passed_iff _).mp yes reject)
      · next ok =>
        have h := (passed_iff _).mpr ok
        rcases List.mem_cons.mp mem with rfl|more
        · exact h
        rw [dfs_reset h,reset hd] at yes
        exact ih yes more

#print axioms mem_tails
#print axioms dfs_reset
#print axioms dfs_use
#print axioms seeds_use
end Replay8
