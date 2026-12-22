import Accounting

/-!
The combinatorial part of the tree verifier. A tape is one chain,
partitioned into unmarked intervals and already forced intervals.
Adjacent forced intervals and empty end intervals are allowed.
-/
namespace IntervalBound

variable {α : Type}

inductive Tape (α : Type) where
| endGap (g : List α)
| pin (g m : List α) (tail : Tape α)

namespace Tape
def word : Tape α → List α
| endGap g => g
| pin g m t => g ++ m ++ t.word

def front : Tape α → List α
| endGap g => g
| pin g _ _ => g

def marks : Tape α → List (List α)
| endGap _ => []
| pin _ m t => m :: t.marks

def gaps : Tape α → List (List α)
| endGap g => [g]
| pin g _ t => g :: t.gaps

def Both (s : α → Int) (l r : List α → Int) : Tape α → Prop
| endGap _ => True
| pin g m t => (g.map s).sum ≤ l m ∧ (t.front.map s).sum ≤ r m ∧
    0 ≤ r m ∧ Both s l r t

/-- Mark a subinterval anywhere in a gap. -/
theorem splice (t : Tape α) (a y b : List α) (h : a ++ y ++ b ∈ t.gaps) :
    ∃ t' : Tape α, t'.word = t.word ∧ t'.marks.Perm (y :: t.marks) := by
  induction t with
  | endGap g =>
    have eq : a ++ y ++ b = g := by simpa [gaps] using h
    exact ⟨pin a y (endGap b), by simp [word,eq], by simp [marks]⟩
  | pin g m t ih =>
    rcases List.mem_cons.mp h with he | hx
    · subst g
      exact ⟨pin a y (pin b m t), by simp [word,List.append_assoc], by simp [marks]⟩
    · obtain ⟨u, hu, hp⟩ := ih hx
      exact ⟨pin g m u, by simp [word,hu],
        (hp.cons m).trans (List.Perm.swap y m t.marks)⟩
end Tape

def Place (F M : List (List α)) : Prop :=
  ∃ U : List (Tape α), U.map Tape.word = F ∧ (U.flatMap Tape.marks).Perm M

theorem first_place {F : List (List α)} {a y b : List α} (h : a ++ y ++ b ∈ F) :
    Place F [y] := by
  obtain ⟨s,t,eq⟩ := List.mem_iff_append.mp h
  refine ⟨s.map Tape.endGap ++ Tape.pin a y (Tape.endGap b) :: t.map Tape.endGap,?_,?_⟩
  · simp [eq,List.map_map,Function.comp_def,Tape.word]
  · have none (z : List (List α)) : (z.map Tape.endGap).flatMap Tape.marks = [] := by
      induction z <;> simp_all [Tape.marks]
    simp [none,Tape.marks]

theorem more_places {F M : List (List α)} (U : List (Tape α))
    (hw : U.map Tape.word = F) (hm : (U.flatMap Tape.marks).Perm M)
    {a y b : List α} (h : a ++ y ++ b ∈ U.flatMap Tape.gaps) :
    Place F (y :: M) := by
  obtain ⟨t,ht,hg⟩ := List.mem_flatMap.mp h
  obtain ⟨t',eq,pm⟩ := t.splice a y b hg
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ht
  refine ⟨p ++ t' :: q,?_,?_⟩
  · simpa only [List.map_append,List.map_cons,eq] using hw
  · simp only [List.flatMap_append,List.flatMap_cons] at hm ⊢
    have pr := (pm.append_right (q.flatMap Tape.marks)).append_left (p.flatMap Tape.marks)
    exact pr.trans (List.perm_middle.trans (hm.cons y))

def val (s : α → Int) (x : List α) : Int := (x.map s).sum
def net (s : α → Int) (C : Int) (x : List α) : Int := val s x - C

theorem perm_sum {L K : List α} (p : L.Perm K) (f : α → Int) :
    (L.map f).sum = (K.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons];omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem cap_chain (s : α → Int) (G : Int) (t : Tape α)
    (caps : ∀ g ∈ t.gaps, val s g ≤ G) :
    val s t.word ≤ (t.marks.map (fun m => val s m + G)).sum + G := by
  induction t with
  | endGap g => simpa [Tape.marks,Tape.word] using caps g (by simp [Tape.gaps])
  | pin g m t ih =>
    have left := caps g (by simp [Tape.gaps])
    have rest := ih fun w h => caps w (by simp [Tape.gaps,h])
    simp only [val,Tape.word,Tape.marks,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at left rest ⊢
    omega

theorem arm_chain (s : α → Int) (l r : List α → Int) (t : Tape α)
    (caps : t.Both s l r) :
    val s t.word ≤ (t.marks.map (fun m => val s m + l m + r m)).sum +
       (match t with | .endGap g => val s g | .pin .. => 0) := by
  induction t with
  | endGap g => simp [Tape.word,Tape.marks]
  | pin g m t ih =>
    obtain ⟨h₁,h₂,h₃,rest⟩ := caps
    have h := ih rest
    have mid : val s t.word ≤ (t.marks.map (fun m => val s m + l m + r m)).sum + r m := by
      cases t <;> simp only [Tape.front,val] at h₂ h ⊢ <;> omega
    simp only [Tape.word,Tape.marks,val,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at mid ⊢
    omega

/-- Pay a deduction on at least one chain with a marked interval. -/
theorem bundle (f g : List α → Int) (T : Int) (U : List (Tape α))
    (h : ∀ t ∈ U, f t.word ≤ (t.marks.map g).sum ∧
       (t.marks ≠ [] → f t.word + T ≤ (t.marks.map g).sum)) :
    ((U.map Tape.word).map f).sum ≤ ((U.flatMap Tape.marks).map g).sum ∧
    (U.flatMap Tape.marks ≠ [] →
      ((U.map Tape.word).map f).sum + T ≤ ((U.flatMap Tape.marks).map g).sum) := by
  induction U with
  | nil => simp
  | cons t U ih =>
    have now := h t (by simp)
    have other := ih fun w hw => h w (by simp [hw])
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append] at *
    constructor
    · omega
    · intro n
      by_cases z : t.marks = []
      · have k := other.2 (by simpa [z] using n)
        omega
      · have k := now.2 z
        omega


/-- In the two verifier branches pay one common cap or the two individual
arm caps. In the latter case, a gap between two marks can be assigned to
the mark following it. The right budget is needed only for a final gap. -/
theorem pay {F M : List (List α)} (s : α → Int) (C X T : Int) (g : List α → Int)
    (U : List (Tape α)) (hw : U.map Tape.word = F)
    (hm : (U.flatMap Tape.marks).Perm M) (hne : M ≠ [])
    (low : X ≤ (F.map (net s C)).sum)
    (one : ∀ t ∈ U, net s C t.word ≤ (t.marks.map g).sum ∧
       (t.marks ≠ [] → net s C t.word + T ≤ (t.marks.map g).sum))
    (less : (M.map g).sum < X + T) : False := by
  have n : U.flatMap Tape.marks ≠ [] := by
    intro eq
    have e := hm.length_eq
    rw [eq, List.length_nil] at e
    exact hne (List.eq_nil_of_length_eq_zero e.symm)
  have bound := (bundle (net s C) g T U one).2 n
  rw [hw,perm_sum hm g] at bound
  omega

def Under (U : List (Tape α)) (s : α → Int) (C : Int) : Prop :=
  ∀ w ∈ U.flatMap Tape.gaps, ∀ a x b, w = a ++ x ++ b → val s x ≤ C

theorem observed {U : List (Tape α)} {s : α → Int} {G : Int}
    (h : Under U s G) (t : Tape α) (ht : t ∈ U) :
    ∀ w ∈ t.gaps, val s w ≤ G := by
  exact fun w hw => h w (List.mem_flatMap.mpr ⟨t,ht,hw⟩) [] w [] (by simp)

theorem no_breach {F M : List (List α)} {s : α → Int} {C : Int} (hc : 0 ≤ C)
    (U : List (Tape α)) (hw : U.map Tape.word = F)
    (hm : (U.flatMap Tape.marks).Perm M)
    (child : ∀ w ∈ U.flatMap Tape.gaps, ∀ a x b, w = a ++ x ++ b →
     FirstHit (C+1) (x.map s) → ¬ Place F (x :: M)) :
    Under U s C := by
  intro w hg a x b eq
  apply Classical.byContradiction
  intro high
  have z : C+1 ≤ (x.map s).sum := by unfold val at high; omega
  obtain ⟨p,y,q,e,m⟩ := minimal_exists (C+1) (x.map s) z
  obtain ⟨u,v,h,k,rfl⟩ := List.map_eq_append_iff.mp e
  obtain ⟨u₁,u₂,e',rfl,rfl⟩ := List.map_eq_append_iff.mp k
  have he : w = (a ++ u₁) ++ u₂ ++ (v ++ b) := by
    simp [eq,h,e',List.append_assoc]
  exact child w hg _ _ _ he ((first_hit_iff (by omega)).mp m)
    (more_places U hw hm (he ▸ hg : (a ++ u₁) ++ u₂ ++ (v ++ b) ∈ U.flatMap Tape.gaps))

theorem shrink_cap {U : List (Tape α)} {s : α → Int} {G : Int}
    (test : ∀ w ∈ U.flatMap Tape.gaps, ∀ a x b, w = a ++ x ++ b →
          Positive (x.map s) → val s x ≤ G) : Under U s G := by
  intro w hw a x b he
  apply residual
  intro p y eq hy
  obtain ⟨u,v,h,rfl,rfl⟩ := List.map_eq_append_iff.mp eq
  exact test w hw (a ++ u) v b (by simp [he,h,List.append_assoc]) hy

/-- One verification node. The child condition applies only to intervals in
gaps, so it creates no ordering or separation requirement between marks. -/
theorem certificate_step {F M : List (List α)}
    (s : α → Int) (C X G : Int) (hc : 0 ≤ C) (hg : G ≤ C)
    (hne : M ≠ []) (low : X ≤ (F.map (net s C)).sum)
    (node : ∀ U : List (Tape α), U.map Tape.word = F → (U.flatMap Tape.marks).Perm M →
      (∀ w ∈ U.flatMap Tape.gaps, ∀ a x b, w = a ++ x ++ b →
          FirstHit (C+1) (x.map s) → ¬ Place F (x :: M)) ∧
      (Under U s C → ∀ w ∈ U.flatMap Tape.gaps, ∀ a x b, w = a ++ x ++ b →
          Positive (x.map s) → val s x ≤ G) ∧
      (Under U s G →
        (M.map (fun x => val s x + G)).sum < X + (C-G) ∨
        ∃ l r : List α → Int, (∀ t ∈ U, t.Both s l r) ∧
          (M.map (fun m => val s m + l m + r m)).sum < X+C)) :
    ¬ Place F M := by
  rintro ⟨U,hw,hm⟩
  obtain ⟨child,bound,endgame⟩ := node U hw hm
  have gc := shrink_cap (bound (no_breach hc U hw hm child))
  rcases endgame gc with h | ⟨l,r,cap,h⟩
  · apply pay s C X (C-G) _ U hw hm hne low _ h
    intro t ht
    have v := cap_chain s G t (observed gc t ht)
    unfold net
    constructor <;> intros <;> omega
  · apply pay s C X C _ U hw hm hne low _ h
    intro t ht
    cases t with
    | endGap g =>
      have v := observed gc _ ht g (by simp [Tape.gaps])
      simp only [Tape.word,Tape.marks,List.map_nil,List.sum_nil,net]
      exact ⟨by omega,fun n => False.elim (n rfl)⟩
    | pin a b u =>
      have v := arm_chain s l r _ (cap _ ht)
      change val s (Tape.pin a b u).word ≤ _ + (0 : Int) at v
      unfold net
      constructor <;> intros <;> omega

end IntervalBound

#print axioms IntervalBound.first_place
#print axioms IntervalBound.more_places
#print axioms IntervalBound.certificate_step
