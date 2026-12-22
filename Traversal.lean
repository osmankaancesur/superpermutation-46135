import Certificate

/- Executable reference traversal, independent of the packed implementations.
   A path is supplied by a prefix-dependent candidate function. -/
namespace IntervalBound.Traversal
variable {α : Type}
variable (next : List α → List α) (s : α → Int) (T : Int)
variable (accept : List α → Bool)

/-- Check hits, continuing only at positive scores strictly below T.
    A zero budget certifies only paths of length at most zero. -/
def visit : Nat → List α → Int → Int → Bool
  | 0, _, _, _ => true
  | n+1, p, z, low => (next p).all fun x =>
    let v := z + s x
    if v ≤ 0 then true
    else if v < T then visit n (p ++ [x]) v (min low v)
    else if v - low < T then accept (p ++ [x]) else true

def Route (p t : List α) : Prop :=
  ∀ l x r, t = l ++ x :: r → x ∈ next (p ++ l)

theorem follow {n : Nat} {p t : List α} {z low : Int}
    (run : visit next s T accept n p z low = true)
    (route : Route next p t) (budget : t.length ≤ n) (ne : t ≠ [])
    (pos : 0 < T) (hit : T ≤ z + val s t) (suffix : z + val s t - low < T)
    (proper : ∀ a b, t = a ++ b → a ≠ [] → b ≠ [] →
      0 < z + val s a ∧ z + val s a < T ∧ val s b < T) :
    accept (p ++ t) = true := by
  induction n generalizing p t z low with
  | zero => simp_all
  | succ n ih =>
    cases t with
    | nil => contradiction
    | cons x xs =>
      have mem : x ∈ next p := by simpa using route [] x xs rfl
      rw [visit, List.all_eq_true] at run
      have step := run x mem
      simp only [val,List.map_cons,List.sum_cons] at hit suffix
      by_cases e : xs = []
      · subst xs
        simp only [List.map_nil,List.sum_nil,Int.add_zero] at hit suffix
        simpa [show ¬ z + s x ≤ 0 by omega, show ¬ z + s x < T by omega, suffix] using step
      have h := proper [x] xs rfl (by simp) e
      simp only [val,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,Int.add_zero] at h
      simp only [if_neg (show ¬ z + s x ≤ 0 by omega), if_pos h.2.1] at step
      rw [show p ++ x :: xs = (p ++ [x]) ++ xs by simp]
      refine ih step ?_ (by simpa using budget) e ?_ ?_ ?_
      · intro l y r eq
        simpa using route (x :: l) y r (by simp [eq])
      · unfold val; omega
      · unfold val; omega
      · intro a b eq _ hb
        have h' := proper (x :: a) b (by simp [eq]) (by simp) hb
        simp only [val,List.map_cons,List.sum_cons] at h' ⊢
        omega

theorem root_data (width : α → Nat) {y : List α}
    (lengths : ∀ x ∈ y, width x ≤ 7) (spare : holes width y ≤ 343)
    (hit : FirstHit 72 (y.map (rowScore width))) :
    y ≠ [] ∧ val (rowScore width) y ≤ 76 ∧ y.length ≤ 769 ∧
      ∃ x t, y = x :: t ∧ width x = 7 := by
  have lo := hit.1
  have total := scoreList width y
  have ne : y ≠ [] := by intro e; simp [e] at lo
  have first : ∃ x t, y = x :: t ∧ width x = 7 ∧ (t.map (rowScore width)).sum < 72 := by
    cases y with
    | nil => contradiction
    | cons x t =>
      have short : (t.map (rowScore width)).sum < 72 := by
        by_cases h : t = []
        · simp [h]
        have q := hit.2 [rowScore width x] (t.map (rowScore width)) rfl
          (by simp) (by simp [h])
        simp only [List.map_cons,List.sum_cons,List.sum_nil] at q
        omega
      refine ⟨x,t,rfl,?_,short⟩
      have hx := lengths x (by simp)
      simp only [List.map_cons,List.sum_cons] at lo
      unfold rowScore at lo short
      omega
  obtain ⟨x,t,e,w,short⟩ := first
  have hi : (y.map (rowScore width)).sum ≤ 76 := by
    rw [e,List.map_cons,List.sum_cons]
    rw [show rowScore width x = 5 by simp [rowScore,w]]
    omega
  exact ⟨ne,hi,by omega,x,t,e,w⟩

theorem covers_root (width : α → Nat) {y : List α}
    (lengths : ∀ x ∈ y, width x ≤ 7) (spare : holes width y ≤ 343)
    (hit : FirstHit 72 (y.map (rowScore width)))
    (route : Route next [] y)
    (run : visit next (rowScore width) 72 accept 769 [] 0 72 = true) :
    accept y = true := by
  obtain ⟨ne,hi,budget,_⟩ := root_data width lengths spare hit
  have lo : 72 ≤ val (rowScore width) y := hit.1
  refine follow next _ _ accept run route budget ne (by decide) (by omega) (by omega) ?_
  intro a b e ha hb
  have h := hit.2 (a.map (rowScore width)) (b.map (rowScore width))
    (by rw [e,List.map_append]) (by simp [ha]) (by simp [hb])
  rw [e,List.map_append,List.sum_append] at h
  unfold val
  omega

#print axioms covers_root
end IntervalBound.Traversal
