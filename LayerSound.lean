import Codec
import Witness

/-! The concrete layer verifier covers the typed, mathematical root
    choices. Correctness does not require the hint generator to be sound. -/
namespace CoverToChains.Concrete.Cut
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal
open Cut40

def store (p : Path) := p.foldl (fun n x => push n x.entry.val x.len) 0

theorem store_snoc (p : Path) (x : R) :
    store (p ++ [x]) = push (store p) x.entry.val x.len := by
  simp [store]

abbrev Sizes (p : Path) := ∀ x ∈ p, 1 ≤ x.len ∧ x.len ≤ 7

theorem bounds (v : Vtx 8) : ∀ i ∈ v.val, i < 16 := by
  intro i hi
  rw [← List.mem_toFinset,v.property.2,Finset.mem_Icc] at hi
  omega

theorem read_snoc {p : Path} {x : R} (lt : x.len ≤ 7) :
    let q := store (p ++ [x])
    width q = x.len ∧ word q = x.entry.val ∧ dropRow q = store p := by
  dsimp only
  rw [store_snoc]
  exact fields _ (bounds _) x.entry.property.length (by omega)

theorem look {p : Path} (sz : Sizes p) (d : Nat) :
    let prev := store p >>> (36*d)
    width prev = 0 ∨ ∃ x ∈ p, width prev = x.len ∧ word prev = x.entry.val := by
  dsimp only
  induction p using List.reverseRecOn generalizing d with
  | nil => left; simp [store,width]
  | append_singleton p x ih =>
    have r := read_snoc (p := p) (sz x (by simp)).2
    cases d with
    | zero =>
      simp only [Nat.mul_zero,Nat.shiftRight_zero]
      exact Or.inr ⟨x,by simp,r.1,r.2.1⟩
    | succ d =>
      rw [shift,r.2.2]
      rcases ih (fun y hy => sz y (List.mem_append_left _ hy)) d with e|⟨y,hy,ey⟩
      · exact Or.inl e
      · exact Or.inr ⟨y,List.mem_append_left _ hy,ey⟩

theorem rotate (v : Vtx 8) {i : Nat} (hi : i ≤ 8) :
    rot v.val i = v.val.rotate i :=
  (List.rotate_eq_drop_append_take (by rw [v.property.length]; exact hi)).symm

theorem one (v : Vtx 8) : turn v.val = (tau2V v).val := by
  rw [← step_eq]
  change turn v.val = door (v.val.rotate 7)
  rw [← rotate _ (by decide)]
  have n := v.property.length
  generalize v.val = w at *
  match w with
  | [_,_,_,_,_,_,_,_] => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_]
  | [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ => simp at n

theorem many (v : Vtx 8) (i : Nat) : block v.val i = (tau2V^[i] v).val := by
  induction i with
  | zero => rfl
  | succ i ih => rw [block,ih,one,Function.iterate_succ_apply']

theorem target_mem {p : Path} {x : R} (ne : p ≠ [])
    (c : Clean NRow.len edge NRow.entries apart (p ++ [x])) :
    x.entry.val ∈ targets (store p) := by
  obtain ⟨y,hy⟩ : ∃ y, p.getLast? = some y := by
    cases h : p.getLast? with
    | none => exact False.elim (ne (List.getLast?_eq_none_iff.mp h))
    | some y => exact ⟨_,rfl⟩
  obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp hy
  have b := read_snoc (p := t) (c.lengths y (by simp)).2
  have a := allowed_ok c
  simp only [allowed,List.getLast?_concat,decide_eq_true_eq] at a
  rw [targets,b.1,b.2.1,many,rotate _ (by decide)]
  exact a

theorem never_cut {p : Path} {x : R}
    (c : Clean NRow.len edge NRow.entries apart (p ++ [x])) (h : Nat) :
    x.len ≤ limit (store p) x.entry.val h := by
  have len := c.lengths x (by simp)
  have sz : Sizes p := fun y hy => c.lengths _ (List.mem_append_left _ hy)
  simp only [limit]
  split
  · rename_i hit
    obtain ⟨_,j,eq⟩ := hit
    by_contra! i
    rcases look sz (h / 512 % 64) with zero|⟨y,hy,wy,ey⟩
    · rw [zero] at j; omega
    rw [wy] at j
    rw [ey,many,many,rotate _ (by omega)] at eq
    have d := c.disjoint
    rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.pairwise_append] at d
    have mem {z : R} {k : Nat} (hk : k < z.len) : tau2V^[k] z.entry ∈ z.entries :=
      List.mem_map.mpr ⟨_,List.mem_range.mpr hk,rfl⟩
    exact d.2.2 _ (List.mem_flatMap.mpr ⟨y,hy,mem j⟩) _
      (mem i) (List.IsRotated.symm ⟨_,eq⟩)
  · exact len.2

#print axioms look
#print axioms target_mem
#print axioms never_cut
theorem step_mem {p : Path} {x : R} {z m : Nat} (ne : p ≠ [])
    (c : Clean NRow.len edge NRow.entries apart (p ++ [x]))
    (zs : z ≤ 71) (ms : m ≤ 71) (pos : 0 < (z : Int) + rowScore NRow.len x)
    (h : Nat) :
    let v := z + 5 - 11 * (7 - x.len)
    state (store (p ++ [x])) v (min m v) ∈ Cut40.step (state (store p) z m) h := by
  dsimp only
  obtain ⟨hp,hz,hm⟩ := unpack_state (store p) (by omega : z < 256) (by omega : m < 256)
  have t := target_mem ne c
  rw [← List.zipIdx_map_fst 0 (targets (store p))] at t
  obtain ⟨⟨a,i⟩,ha,e⟩ := List.mem_map.mp t
  change a = x.entry.val at e
  subst a
  rw [Cut40.step,hp]
  apply List.mem_flatMap.mpr
  refine ⟨_,ha,?_⟩
  rw [children,hp,hz,hm,List.mem_filterMap]
  have xl := (c.lengths x (by simp)).1
  have lim := never_cut c (h >>> (15*i))
  refine ⟨x.len-1,List.mem_range.mpr (by dsimp; omega),?_⟩
  dsimp only
  rw [Nat.sub_add_cancel xl,store_snoc]
  unfold rowScore at pos
  split
  · omega
  · rfl

def Ready (roots : Marks) (d k : Nat) (src : List Nat) : Prop :=
  ∀ (p : Path), p.length = d → Sizes p → ∀ z m : Nat, z ≤ 71 → m ≤ 71 →
    state (store p) z m ∈ src →
    visit choices (rowScore NRow.len) 72 (listed roots) k p z m = true

theorem before {roots : Marks} {d k : Nat} (pos : 0 < d)
    {src dst : List Nat} (l : Layer src dst)
    (r : Ready roots (d+1) k dst) : Ready roots d (k+1) src := by
  intro p plen sz z m zs ms member
  have ne : p ≠ [] := by intro e; simp [e] at plen; omega
  obtain ⟨h,full⟩ := l.cover _ member
  rw [visit,List.all_eq_true]
  intro x hx
  dsimp only
  by_cases skip : (z : Int) + rowScore NRow.len x ≤ 0
  · simp [skip]
  classical
  have cl := (of_decide_eq_true (List.mem_filter.mp hx).2).1
  let v := z + 5 - 11 * (7 - x.len)
  have e : (v : Int) = (z : Int) + rowScore NRow.len x := by
    dsimp [v,rowScore] at *
    omega
  obtain ⟨mem,limit⟩ := full _ (step_mem ne cl zs ms (by omega) h)
  have lim : v ≤ 71 := by
    have small : v < 256 := by dsimp [v]; omega
    rw [(unpack_state _ small (show min m v < 256 by omega)).2.1] at limit
    exact limit
  rw [if_neg skip,if_pos (show (z : Int) + rowScore NRow.len x < 72 by omega)]
  have sub := r (p ++ [x]) (by simp [plen]) cl.lengths v (min m v) lim (by omega) mem
  rw [show ((min m v : Nat) : Int) = min (m : Int) (v : Int) by omega,e] at sub
  exact sub

theorem reduce {roots : Marks} {d k n : Nat} (pos : 0 < d)
    {src dst : List Nat} (l : Levels n src dst)
    (r : Ready roots (d+n) k dst) : Ready roots d (k+n) src := by
  induction l generalizing k with
  | same => exact r
  | @add n src mid dst q t ih =>
    have w := before (d := d+n) (by omega) t r
    have v := ih w
    rwa [show k+(n+1) = (k+1)+n by omega]

theorem start {roots : Marks} (r : Ready roots 1 768 [beginState]) : RootRun roots := by
  rw [RootRun,visit,List.all_eq_true]
  intro x hx
  classical
  have a := (of_decide_eq_true (List.mem_filter.mp hx).2).2 rfl
  obtain ⟨y,l⟩ := x
  change y = idVtx 8 ∧ l = 7 at a
  obtain ⟨rfl,rfl⟩ := a
  exact r [⟨idVtx 8,7⟩] rfl (by simp [Sizes]) 5 5 (by decide) (by decide) (by exact List.mem_cons_self)

#print axioms step_mem
#print axioms before
#print axioms reduce
#print axioms start

end CoverToChains.Concrete.Cut
