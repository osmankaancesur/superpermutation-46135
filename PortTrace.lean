import Occupancy
import Guide

/-! A menu key records a genuine suffix of the current path. Relative
    completion numbers are unchanged by normalization, and dropping a
    prefix forgets the first incoming edge of the remaining suffix. -/
namespace CoverToChains.Concrete.Replay
open Replay8 Replay8.Guide S8Blue.Words SuperpermLowerBounds Hunter PreimageChain
open IntervalBound IntervalBound.Traversal
open W (vertexCode)

variable {x y : R} {k : Nat} {p : Path} {key : List Nat}

structure Port (y x : R) (k : Nat) : Prop where
  lt : k < 5
  get : (completions y.exit.val)[k]? = some x.entry.val

theorem link {M : S8Blue.Walk.Stack} (prev : p.getLast? = some y)
    (ok : Free NRow.len edge NRow.entries apart (W.listOf M) (p++[x])) :
    ∃ k, Port y x k := by
  have yp := List.mem_of_mem_getLast? prev
  have sy := ok.clean.lengths y (List.mem_append_left _ yp)
  have sx := ok.clean.lengths x (by simp)
  have ne : apart y.lastEntry x.entry := by
    intro bad
    exact W.unused (b:=false) ok y (Or.inl yp) _ (x.entry_mem sx.1)
      _ (y.lastEntry_mem sy.1) (List.IsRotated.symm bad)
  have e : edge y x = 3 := by
    obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp prev
    have h := ok.clean.links
    rw [List.append_assoc] at h
    exact drop_links edge (l:=t) (r:=[y,x]) h _ (by simp [seams])
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp (five_complete e ne)
  exact ⟨i, by rw [← (five_nodup y.exit).1]; exact (List.getElem?_eq_some_iff.mp h).1,h⟩

theorem Port.code (step : Port y x k) :
    forward (vertexCode y.lastEntry) k = vertexCode x.entry := by
  obtain ⟨w,e,r⟩ := W.forward_at y.lastEntry step.lt
  change (completions y.exit.val)[k]? = some w at e
  rw [r,Option.some.inj (e.symm.trans step.get)]

private theorem completions_map (f : Nat → Nat) (l : List Nat) :
    completions (l.map f) = (completions l).map (List.map f) := by
  match l with
  | [] | [_] | [_,_] | _::_::_::_ => simp [completions]

theorem Port.moved (step : Port y x k) (f : Relabelling 8) :
    Port (renameRow f y) (renameRow f x) k := by
  have e : (renameRow f y).exit = relabelV f y.exit := by
    simp only [NRow.exit,renameRow,relabelV_sigmaInv,move_iter]
  refine ⟨step.lt,?_⟩
  rw [e,relabelV_val,completions_map,List.getElem?_map,step.get]
  rfl

inductive Steps : R → Path → List Nat → Prop
  | nil (x : R) : Steps x [] []
  | cons {x y : R} {k : Nat} {t : Path} {ds : List Nat}
      (move : Port x y k) (rest : Steps y t ds) :
      Steps x (y::t) ((5*(7-y.len)+k)::ds)

def Tracks (p : Path) (key : List Nat) : Prop :=
  ∃ (l : Path) (x : R) (t : Path) (ds : List Nat),
    p = l ++ x::t ∧ key = 5*(7-x.len)::ds ∧ Steps x t ds

theorem last_tracks (prev : p.getLast? = some y) : Tracks p [5*(7-y.len)] := by
  obtain ⟨t,h⟩ := List.getLast?_eq_some_iff.mp prev
  exact ⟨t,y,[],[],h,rfl,Steps.nil y⟩

theorem Steps.snoc {u : R} {t : Path} {ds : List Nat} (h : Steps u t ds)
    (prev : (u::t).getLast? = some y) (step : Port y x k) :
    Steps u (t++[x]) (ds++[5*(7-x.len)+k]) := by
  induction h with
  | nil z =>
    have eq : z = y := Option.some.inj prev
    subst z
    exact .cons step (.nil _)
  | cons m _ ih => exact .cons m (ih (by simpa using prev))

theorem Tracks.snoc (tracks : Tracks p key) (prev : p.getLast? = some y)
    (step : Port y x k) : Tracks (p++[x]) (key++[5*(7-x.len)+k]) := by
  obtain ⟨l,z,t,ds,rfl,rfl,h⟩ := tracks
  have last : (z::t).getLast? = some y := by simpa using prev
  exact ⟨l,z,t++[x],_,by simp,rfl,h.snoc last step⟩

theorem Tracks.drop (h : Tracks p key) (n : Nat)
    (ne : norm (key.drop n) ≠ []) : Tracks p (norm (key.drop n)) := by
  induction n generalizing key with
  | zero =>
    obtain ⟨l,z,t,ds,e,rfl,st⟩ := h
    exact ⟨l,z,t,ds,e,by simp [norm],st⟩
  | succ n ih =>
    obtain ⟨l,z,t,ds,e,rfl,st⟩ := h
    cases st with
    | nil => simp [norm] at ne
    | @cons _ w j r js step rest =>
      have nt : Tracks p (5*(7-w.len)::js) :=
        ⟨l++[z],w,r,js,by simp [e],rfl,rest⟩
      have eq : norm (((5*(7-z.len))::(5*(7-w.len)+j)::js).drop (n+1)) =
          norm ((5*(7-w.len)::js).drop n) := by
        cases n with
        | zero =>
          have := step.lt
          simp only [List.drop_succ_cons,List.drop_zero,norm]
          congr 2
          omega
        | succ n => rfl
      rw [eq] at ne ⊢
      exact ih nt ne

theorem Tracks.suffix_of {ys : List Nat} (h : Tracks p key)
    (suf : suffix key ys = true) (ne : ys ≠ []) : Tracks p ys := by
  have eq := eq_of_beq (show (norm (key.drop (key.length-ys.length)) == ys) = true from suf)
  exact eq ▸ h.drop _ (ne ∘ eq.symm.trans)

#print axioms link
#print axioms Port.moved
#print axioms Tracks.snoc
#print axioms Tracks.suffix_of
end CoverToChains.Concrete.Replay
