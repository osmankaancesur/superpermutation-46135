import PortTrace

/-! The packed replay of a key computes exactly the relabelled suffix
    and its final entry. A failed clearance test inside that suffix
    cannot suppress a legal extension of the full path. -/
namespace CoverToChains.Concrete.Replay
open Replay8 Replay8.Guide S8Blue.Words SuperpermLowerBounds Hunter PreimageChain
open IntervalBound IntervalBound.Traversal
open W (vertexCode)
variable {x y z : R} {t : Path} {ds : List Nat}

private theorem extend_ok {k : Nat} (h : Port x y k) (sy : y.len ≤ 7) (t : Path) :
    Guide.extend (Cut.store t, vertexCode x.lastEntry) (5*(7-y.len)+k) =
      (Cut.store (t++[y]),vertexCode y.lastEntry) := by
  have lt := h.lt
  have a : (5*(7-y.len)+k)%5 = k := by omega
  have b : 7-(5*(7-y.len)+k)/5 = y.len := by omega
  simp only [Guide.extend,a,b,h.code,Cut.store_snoc]
  rw [W.turn_ok y.entry (by omega : y.len-1 ≤ 7)]
  rfl

theorem Steps.run (h : Steps x t ds) (f : Relabelling 8) (l : Path)
    (sz : Cut.Sizes t) (prev : (x::t).getLast? = some z) :
    ds.foldl Guide.extend (Cut.store (l++[renameRow f x]),vertexCode (renameRow f x).lastEntry) =
    (Cut.store (l++(x::t).map (renameRow f)),vertexCode (renameRow f z).lastEntry) := by
  induction h generalizing l with
  | nil a =>
    have e : a = z := Option.some.inj prev
    subst z
    rfl
  | @cons a b k r js mv _ ih =>
    have size : (renameRow f b).len ≤ 7 := (sz b (by simp)).2
    rw [List.foldl_cons]
    have e := extend_ok (mv.moved f) size (l++[renameRow f a])
    change Guide.extend _ (5*(7-b.len)+k) = _ at e
    rw [e,ih _ (fun v hv => sz v (List.mem_cons_of_mem _ hv)) (by simpa using prev)]
    simp

theorem played (h : Steps x t ds) (sz : Cut.Sizes (x::t))
    (prev : (x::t).getLast? = some z) :
    let f := normRelabelling x.entry
    play (5*(7-x.len)::ds) =
      (Cut.store ((x::t).map (renameRow f)),vertexCode (renameRow f z).lastEntry) := by
  let f := normRelabelling x.entry
  have sx := (sz x List.mem_cons_self).2
  have base : (renameRow f x).entry = idVtx 8 := relabelV_normRelabelling x.entry
  have id : vertexCode (renameRow f x).entry = 2271560481 := by rw [base]; rfl
  have st : single 2271560481 (5*(7-x.len)/5) = Cut.store [renameRow f x] := by
    rw [single,show 7-5*(7-x.len)/5 = x.len by omega,← id]
    change x.len + 16 * vertexCode (renameRow f x).entry =
      x.len + 16 * (vertexCode (renameRow f x).entry + wbase * 0)
    simp
  have w : turn 2271560481 (7-5*(7-x.len)/5-1) = vertexCode (renameRow f x).lastEntry := by
    rw [show 7-5*(7-x.len)/5 = x.len by omega,← id,W.turn_ok _ (by omega : x.len-1 ≤ 7)]
    rfl
  rw [play,st,w]
  exact h.run f [] (fun v hv => sz v (List.mem_cons_of_mem _ hv)) prev

private theorem renamed_entries (f : Relabelling 8) (x : R) :
    (renameRow f x).entries = x.entries.map (relabelV f) := by
  simp only [NRow.entries,renameRow,List.map_map,Function.comp_def,move_iter]

theorem renamed_free {p l : Path} {M : S8Blue.Walk.Stack} (f : Relabelling 8)
    (h : W.Avoids M (l++p) y) :
    W.Avoids [] (p.map (renameRow f)) (renameRow f y) := by
  intro u hu a ha b hb
  simp only [W.listOf,List.map_nil,List.flatten_nil,List.not_mem_nil,or_false] at hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  rw [renamed_entries] at ha hb
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
  intro bad
  exact h v (Or.inl (List.mem_append_right _ hv)) d hd e he
    ((relabelV_isRotated_iff f d e).mp bad)

theorem capacity_ok {p : Path} {M : S8Blue.Walk.Stack} {g : Profile} {k : Nat}
    (h : Tracks p g.key) (sz : Cut.Sizes p) (prev : p.getLast? = some z)
    (step : Port z y k) (sy : y.len ≤ 7) (no : W.Avoids M p y) :
    y.len ≤ capacity g k := by
  obtain ⟨l,u,r,js,rfl,key,moves⟩ := h
  let f := normRelabelling u.entry
  have sizes : Cut.Sizes (u::r) := fun v hv => sz v (List.mem_append_right _ hv)
  have after : Cut.Sizes ((u::r).map (renameRow f)) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact sizes w hw
  have last : (u::r).getLast? = some z := by simpa using prev
  have eq := played moves sizes last
  dsimp only at eq
  rw [capacity,key,eq]
  dsimp only
  rw [(step.moved (normRelabelling u.entry)).code]
  exact W.room_ok (x:=renameRow f y) (e:=side) (by simp [W.Read,side]) after sy (renamed_free f no) _

#print axioms played
#print axioms capacity_ok
end CoverToChains.Concrete.Replay
