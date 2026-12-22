import CertifiedCut

/-! Two stand-alone consequences of the concrete kernel evaluation.
    Neither has a search-success hypothesis. -/
namespace CoverToChains.Concrete.Cut
open Cut40 SuperpermLowerBounds IntervalBound IntervalBound.Traversal

/-- Any mathematical first hit in the normalized domain needs a suffix. -/
theorem no_short {p : Path} (route : Route choices [] p)
    (hit : FirstHit 72 (p.map (rowScore NRow.len))) : 40 < p.length := by
  have nil : Ready [] 40 0 Data.depth40 := by intro _ _ _ _ _ _ _ _; rfl
  have r := reduce (d := 1) (k := 0) (by decide) Data.complete nil
  have run : visit choices (rowScore NRow.len) 72 (listed []) 40 [] 0 72 = true := by
    rw [visit,List.all_eq_true]
    intro x hx
    classical
    have a := (of_decide_eq_true (List.mem_filter.mp hx).2).2 rfl
    obtain ⟨y,l⟩ := x
    change y = idVtx 8 ∧ l = 7 at a
    obtain ⟨rfl,rfl⟩ := a
    exact r [⟨idVtx 8,7⟩] rfl (by simp [Sizes]) 5 5 (by decide) (by decide) List.mem_cons_self
  have ne : p ≠ [] := by
    intro e
    simp [e,FirstHit] at hit
  have rough : val (rowScore NRow.len) p ≤ 76 := by
    obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil ne
    have h : (t.map (rowScore NRow.len)).sum < 72 := by
      by_cases u : t = []
      · simp [u]
      have k := hit.2 [rowScore NRow.len x] (t.map (rowScore NRow.len)) rfl
        (by simp) (by simp [u])
      simp only [List.map_cons,List.sum_cons,List.sum_nil,Int.add_zero] at k
      omega
    have top : rowScore NRow.len x ≤ 5 := by unfold rowScore; omega
    simp only [val,List.map_cons,List.sum_cons]; omega
  have ge : 72 ≤ val (rowScore NRow.len) p := hit.1
  by_contra! short
  have ok := follow choices _ _ (listed []) run route short ne (by decide) (by omega)
    (by omega) (by
      intro u v eq un vn
      have h := hit.2 (u.map (rowScore NRow.len)) (v.map (rowScore NRow.len))
        (by rw [eq,List.map_append]) (by simp [un]) (by simp [vn])
      rw [eq,List.map_append,List.sum_append] at h
      unfold val; omega)
  simp [listed] at ok

/-- Includes the last prefix. This lemma only asks that every prefix
    score is positive. Its upper bound is proved by the layers. -/
def Live (p : Path) : Prop :=
  ∀ l t, p = l ++ t → l ≠ [] → 0 < val (rowScore NRow.len) l

/-- Expose the exact state, including the stored history. -/
theorem packed_arrival {j : Nat} {L : List Nat} (layers : Levels j [beginState] L)
    {p : Path} (len : p.length = j+1) (route : Route choices [] p) (live : Live p) :
    Sizes p ∧ ∃ z m : Nat, z ≤ 71 ∧ m ≤ 71 ∧
      (z : Int) = val (rowScore NRow.len) p ∧ state (store p) z m ∈ L := by
  generalize srcEq : [beginState] = src at layers
  induction layers generalizing p with
  | same =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    classical
    have h : x ∈ choices [] := route [] x [] rfl
    have a := (of_decide_eq_true (List.mem_filter.mp h).2).2 rfl
    obtain ⟨y,l⟩ := x
    change y = idVtx 8 ∧ l = 7 at a
    obtain ⟨rfl,rfl⟩ := a
    rw [← srcEq]
    exact ⟨by simp [Sizes],5,5,by decide,by decide,rfl,List.mem_cons_self⟩
  | @add n src mid dst prev next ih =>
    obtain ⟨t,x,rfl⟩ : ∃ t x, p = t ++ [x] := by
      cases e : p.getLast? with
      | none => simp [List.getLast?_eq_none_iff.mp e] at len
      | some x =>
        obtain ⟨t,h⟩ := List.getLast?_eq_some_iff.mp e
        exact ⟨t,x,h⟩
    have tlen : t.length = n+1 := by simpa using len
    have sub : Route choices [] t := by
      intro l y a w
      exact route l y (a ++ [x]) (by simp [w])
    have li : Live t := fun l r eq ne => live l (r ++ [x]) (by simp [eq]) ne
    obtain ⟨_,z,m,zs,ms,eq,mem⟩ := ih tlen sub li srcEq
    have ne : t ≠ [] := by intro e; simp [e] at tlen
    classical
    have hx : x ∈ choices t := by simpa using route t x [] rfl
    have cl := (of_decide_eq_true (List.mem_filter.mp hx).2).1
    have pos := live (t ++ [x]) [] (by simp) (by simp)
    have w : val (rowScore NRow.len) (t ++ [x]) = (z : Int) + rowScore NRow.len x := by
      simp [val,List.map_append,eq]
    rw [w] at pos
    obtain ⟨h,branch⟩ := next.cover _ mem
    obtain ⟨incl,le⟩ := branch _ (step_mem ne cl zs ms pos h)
    let v := z+5-11*(7-x.len)
    have small : v < 256 := by dsimp [v]; omega
    rw [(unpack_state _ small (show min m v < 256 by omega)).2.1] at le
    refine ⟨cl.lengths,v,min m v,le,by omega,?_,incl⟩
    rw [w]
    unfold rowScore at *
    dsimp [v]; omega

theorem arrives {j : Nat} {L : List Nat} (layers : Levels j [beginState] L)
    {p : Path} (len : p.length = j+1) (route : Route choices [] p) (live : Live p) :
    ∃ q ∈ L, restore p.length (history q) = some p ∧
      (score q : Int) = val (rowScore NRow.len) p ∧ score q ≤ 71 := by
  have h := packed_arrival layers len route live
  obtain ⟨sizes,z,m,hz,hm,e,mem⟩ := h
  refine ⟨_,mem,?_⟩
  have w := unpack_state (store p) (by omega : z < 256) (by omega : m < 256)
  rw [w.1,w.2.1]
  exact ⟨restore_store sizes,e,hz⟩

theorem complete40 {p : Path} (len : p.length = 40)
    (route : Route choices [] p) (live : Live p) :
    ∃ q ∈ Data.depth40, restore 40 (history q) = some p ∧
      (score q : Int) = val (rowScore NRow.len) p ∧ score q ≤ 71 := by
  simpa only [len] using arrives Data.complete len route live

#print axioms no_short
#print axioms complete40
end CoverToChains.Concrete.Cut
