import BlueprintSound
import Columns

/-! All in-range transition instructions produce a genuine seam
    of weight exactly three. The forward coverage lemma is in Five. -/
namespace CoverToChains.Concrete.Blue
open S8Blue SuperpermLowerBounds Hunter PreimageChain IntervalBound

theorem segment (u : Vtx 8) {t : List ℕ} (mem : t ∈ completions u.val) :
    IsPermWord 8 t ∧ wt 8 u.val t = 3 := by
  have len := u.property.length
  obtain ⟨a,b,c,d,l,e⟩ : ∃ a b c d l, u.val = a :: b :: c :: d :: l := by
    rcases hg : u.val with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩
    all_goals first | exact ⟨a,b,c,d,l,rfl⟩ | rw [hg] at len; simp at len
  have nd := u.property.1
  rw [e] at len nd mem ⊢
  simp only [List.length_cons] at len
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have tform : ∃ f : List ℕ, t = (d::l) ++ f ∧ [a,b,c].Perm f := by
    simp only [completions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,rfl,List.Perm.cons _ (List.Perm.swap _ _ _)⟩
    · exact ⟨_,rfl,List.Perm.swap _ _ _⟩
    · exact ⟨_,rfl,(List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))⟩
    · exact ⟨_,rfl,(List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)⟩
    · exact ⟨_,rfl,List.reverse_perm [a,b,c] |>.symm⟩
  obtain ⟨f,rfl,p⟩ := tform
  constructor
  · apply u.property.perm
    rw [e]
    exact (List.perm_append_comm (l₁:=[a,b,c]) (l₂:=d::l)).trans (p.append_left _)
  have high : wt 8 (a::b::c::d::l) ((d::l)++f) ≤ 3 :=
    wt_le (by decide) (by decide) (by
      change d::l = ((d::l)++f).take (8-3)
      rw [List.take_left' (by simp; omega)])
  have low := wt_spec (k:=8) (u:=a::b::c::d::l) (v:=(d::l)++f)
    (by decide) (by simp; omega)
  have one : wt 8 (a::b::c::d::l) ((d::l)++f) ≠ 1 := by
    intro z
    rw [z] at low
    exact nd.2.1.2.1 (List.cons.inj low.2.2).1
  have two : wt 8 (a::b::c::d::l) ((d::l)++f) ≠ 2 := by
    intro z
    rw [z] at low
    exact nd.2.2.1.1 (List.cons.inj low.2.2).1
  omega

theorem next_edge (x : R) (c w : Nat) (legal : (c / 8) % 8 ≤ 4) :
    edge x ⟨nextVertex x c,w⟩ = 3 := by
  let t := completions (leave x).val
  let i := (c/8)%8
  have h : i < t.length := by rw [(five_nodup _).1]; exact Nat.lt_succ_of_le legal
  have a := segment (leave x) (List.getElem_mem h)
  let v : Vtx 8 := ⟨t[i],a.1⟩
  have eq : nextVertex x c = v := by
    change vertex (t[i]?.getD []) = v
    rw [List.getElem?_eq_getElem h]
    change (asVertex v.val).getD _ = v
    rw [asVertex_val]; rfl
  rw [eq]
  change wt 8 x.exit.val v.val = 3
  rw [← leave_eq]
  exact a.2

#print axioms segment
#print axioms next_edge
end CoverToChains.Concrete.Blue
