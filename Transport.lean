import Certificate

namespace IntervalBound.Transport
variable {α : Type} (f g : α → α)

def recode : Tape α → Tape α
  | .endGap a => .endGap (a.map f)
  | .pin a m t => .pin (a.map f) (m.map f) (recode t)

theorem recode_word (t : Tape α) : (recode f t).word = t.word.map f := by
  induction t <;> simp_all [Tape.word,recode]

theorem recode_front (t : Tape α) : (recode f t).front = t.front.map f := by
  cases t <;> rfl

theorem recode_marks (t : Tape α) : (recode f t).marks = t.marks.map (List.map f) := by
  induction t <;> simp_all [Tape.marks,recode]

theorem recode_gaps (t : Tape α) : (recode f t).gaps = t.gaps.map (List.map f) := by
  induction t <;> simp_all [Tape.gaps,recode]

theorem all_gaps (U : List (Tape α)) :
    (U.map (recode f)).flatMap Tape.gaps = (U.flatMap Tape.gaps).map (List.map f) := by
  simp only [List.flatMap_map,List.map_flatMap,recode_gaps]

theorem undo (e : ∀ x, g (f x) = x) (l : List α) : (l.map f).map g = l := by
  simp [List.map_map,Function.comp_def,e]

variable {s : α → Int}
theorem scores (h : ∀ x, s (f x) = s x) (l : List α) : (l.map f).map s = l.map s := by
  simp [List.map_map,Function.comp_def,h]

theorem both (h : ∀ x, s (f x) = s x) (l r : List α → Int) (t : Tape α)
    (good : (recode f t).Both s l r) :
    t.Both s (l ∘ List.map f) (r ∘ List.map f) := by
  induction t with
  | endGap => trivial
  | pin a m t ih =>
    simp only [recode,Tape.Both,recode_front,scores f h] at good
    exact ⟨good.1,good.2.1,good.2.2.1,ih good.2.2.2⟩

theorem under {U : List (Tape α)} {C : Int} (h : ∀ x, s (f x) = s x)
    (good : Under U s C) : Under (U.map (recode f)) s C := by
  intro w hw a x b e
  rw [all_gaps] at hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨p,q,rfl,hp,rfl⟩ := List.map_eq_append_iff.mp e
  obtain ⟨u,y,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp hp
  simpa only [val,scores f h] using good _ hv u y q rfl

theorem pull (fg : ∀ x, f (g x) = x) (gf : ∀ x, g (f x) = x)
    (h : ∀ x, s (f x) = s x) {C X G : Int} {M kids : List (List α)} {U : List (Tape α)}
    (ev : LocalEvidence s C X G M kids (U.map (recode f))) :
    LocalEvidence s C X G (M.map (List.map g)) (kids.map (List.map g)) U := by
  have hg : ∀ x, s (g x) = s x := fun x => (h (g x)).symm.trans (congrArg s (fg x))
  obtain ⟨hit,small,stop⟩ := ev
  refine ⟨?_,?_,?_⟩
  · intro w hw a x b e first
    have mem : w.map f ∈ (U.map (recode f)).flatMap Tape.gaps := by
      rw [all_gaps]; exact List.mem_map_of_mem hw
    exact List.mem_map.mpr ⟨x.map f,hit _ mem (a.map f) _ (b.map f) (by simp [e])
      (by simpa only [scores f h] using first), undo f g gf x⟩
  · intro below w hw a x b e pos
    have mem : w.map f ∈ (U.map (recode f)).flatMap Tape.gaps := by
      rw [all_gaps]; exact List.mem_map_of_mem hw
    have k := small (under f h below) _ mem (a.map f) (x.map f) (b.map f) (by simp [e])
      (by simpa only [scores f h] using pos)
    simpa only [val,scores f h] using k
  · intro below
    rcases stop (under f h below) with k|⟨l,r,bound,k⟩
    · left
      simpa only [List.map_map,Function.comp_def,val,scores g hg] using k
    right
    refine ⟨l ∘ List.map f,r ∘ List.map f,fun t ht =>
      both f h l r t (bound _ (List.mem_map_of_mem ht)),?_⟩
    simp only [List.map_map,Function.comp_def,val] at k ⊢
    simp [hg,fg]
    exact k

theorem back (fg : ∀ x, f (g x) = x) (gf : ∀ x, g (f x) = x)
    (width : α → Nat) (h : ∀ x, width (f x) = width x)
    {F M : List (List α)} {q : Int}
    (cert : Certified width (F.map (List.map f)) q M) :
    Certified width F q (M.map (List.map g)) := by
  induction cert with
  | @node M ne a b G ha hb slope bound kids test _ ih =>
    refine Certified.node (by simp [ne]) a b G ha hb slope bound (kids.map (List.map g)) ?_ ?_
    · intro U eq perm
      apply pull f g fg gf (s := scoreAt width a b) (by simp [scoreAt,h])
      apply test
      · rw [← eq]
        simp only [List.map_map,Function.comp_def,recode_word]
      · have p := perm.map (List.map f)
        rw [show (M.map (List.map g)).map (List.map f) = M from
          undo (List.map g) (List.map f) (undo g f fg) M] at p
        simp only [List.flatMap_map,List.map_flatMap,recode_marks] at p ⊢
        exact p
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact ih x hx

#print axioms back
end IntervalBound.Transport
