import TableLaw
import WalkMoves

/-! From row tags to paths and back. Only in-range marks need an
    origin. Absence of false collisions is the required direction. -/
namespace CoverToChains.Concrete.Replay
open Replay8 S8Blue.Words SuperpermLowerBounds Hunter PreimageChain IntervalBound
open W (vertexCode)

variable {s : ByteArray} {x y : R} {p r : Path} {b : Board}

theorem pack_tag (size : x.len ≤ 7) :
    encode x / 8 = vertexCode x.entry ∧ encode x % 8 = x.len := by
  unfold encode tag
  omega

theorem tag_inj (sx : x.len ≤ 7) (sy : y.len ≤ 7) (eq : encode x = encode y) :
    x = y := by
  have a := pack_tag sx
  have q := pack_tag sy
  rw [eq] at a
  have e := W.inject (a.1.symm.trans q.1)
  have n := a.2.symm.trans q.2
  cases x; cases y
  simp_all only

theorem path_inj (sp : Cut.Sizes p) (sr : Cut.Sizes r)
    (e : p.map encode = r.map encode) : p = r := by
  induction p generalizing r with
  | nil => simpa using e
  | cons a t ih =>
    cases r with
    | nil => contradiction
    | cons b l =>
      simp only [List.map_cons,List.cons.injEq] at e
      obtain ⟨rfl,h⟩ := And.intro (tag_inj (sp a (by simp)).2 (sr b (by simp)).2 e.1) e.2
      rw [ih (fun z hz => sp z (by simp [hz])) (fun z hz => sr z (by simp [hz])) h]

theorem last_code (size : x.len ≤ 7) (p : Path) :
    Cut.store (p++[x]) / 16 % wbase = vertexCode x.entry := by
  rw [vertexCode,← (Cut.read_snoc (p:=p) size).2.1,Cut40.word,W.truncated]
  rfl

theorem unpacked (sz : Cut.Sizes p) :
    unpackRows p.length (Cut.store p) = p.map encode := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton t a ih =>
    have n := (sz a (by simp)).2
    obtain ⟨w,_,d⟩ := Cut.read_snoc (p:=t) n
    rw [List.length_append,List.length_singleton,unpackRows,d,w,last_code n,
        ih (fun y hy => sz y (List.mem_append_left _ hy)),List.map_append]
    rfl

def Occupied (b : Board) (s : ByteArray) (p : Path) :=
  s.size = 5040 ∧ ∀ i, test s i = true →
    ∃ y ∈ p, ∃ v ∈ y.entries, i = number b.c (vertexCode v)

theorem blank (b : Board) : Occupied b emptyBoard [] := by
  refine ⟨by rw [← ByteArray.size_data]; exact Array.size_replicate,?_⟩
  intro i h
  rw [clear_board] at h
  contradiction

theorem add_cell (a : Occupied b s p) (sz : x.len ≤ 7) :
    Occupied b (write s (cell b x) 1) (p++[x]) := by
  refine ⟨by rw [size_write,a.1],?_⟩
  intro i h
  rw [test_iff,size_write] at h
  by_cases hit : i ∈ points (cell b x)
  · exact ⟨x,by simp, point_mem sz hit (by rw [← a.1]; exact h.1)⟩
  rw [read_write _ _ _ _ h.1,if_neg hit] at h
  obtain ⟨y,hy,v,hv,e⟩ := a.2 i ((test_iff s i).mpr h)
  exact ⟨y,List.mem_append_left _ hy,v,hv,e⟩

theorem fill_path (sz : Cut.Sizes p) (b : Board) :
    Occupied b (shade b (p.map encode) emptyBoard) p := by
  induction p using List.reverseRecOn with
  | nil => exact blank b
  | append_singleton p x ih =>
    have n := (sz x (by simp)).2
    rw [List.map_append,shade,List.foldl_append,List.map_singleton,List.foldl_cons,
        List.foldl_nil,(pack_tag n).1,(pack_tag n).2]
    exact add_cell (ih (fun y hy => sz y (List.mem_append_left _ hy))) n

theorem no_collision {M : S8Blue.Walk.Stack} (sz : x.len ≤ 7)
    (a : Occupied b s ((W.listOf M).flatten++p)) (free : W.Avoids M p x) :
    collides s (cell b x) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨i,hi,inuse⟩ := (collision s (cell b x)).mp yes
  have lt : i < 5040 := by rw [← a.1]; exact ((test_iff _ _).mp inuse).1
  obtain ⟨v,hv,e⟩ := point_mem sz hi lt
  obtain ⟨y,hy,w,hw,f⟩ := a.2 _ inuse
  have dis := free y (Or.symm (List.mem_append.mp hy)) v hv w hw
  exact different dis (show number b.c (vertexCode v) < 5040 by rwa [← e]) (e.symm.trans f)

#print axioms path_inj
#print axioms unpacked
#print axioms fill_path
#print axioms no_collision
end CoverToChains.Concrete.Replay
