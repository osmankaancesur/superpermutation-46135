import Simulate
import LightTrees

/-! Exact correspondence between every allowed output of the
    numerical check and the mathematical path of its fixed node. -/
namespace CoverToChains.Concrete.Replay
open Replay8 S8Blue S8Blue.Words Blue SuperpermLowerBounds Hunter PreimageChain
open IntervalBound IntervalBound.Traversal

theorem tags_ok {c t : Nat} {p : Path} (h : W.Matches c t p) :
    rowTags c t = p.map encode := by
  apply List.ext_getElem
  · simp [rowTags,h.1]
  intro i _ hi
  have lt : i < p.length := by simpa using hi
  have e := h.2 i lt
  simp only [rowTags,List.getElem_map,List.getElem_range,encode,e.1,e.2,raw]

theorem payload {n a b t H : Nat} {xs : List Spec} {ys : List Sheet}
    (valid : ∀ x ∈ xs, validate n a b t H x = true)
    (ok : both (aligns n) xs ys = true) :
    Recognizes (xs.map path) [] (initialPaths xs ys) := by
  intro p sz mem
  rw [List.nil_append]
  induction xs generalizing ys with
  | nil => cases ys <;> contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [both,Bool.and_eq_true] at ok
      rw [List.map_cons,List.mem_cons]
      change p.map encode ∈ pathTags x y :: initialPaths xs ys at mem
      rcases List.mem_cons.mp mem with first|later
      · left
        have v := valid x List.mem_cons_self
        have w := ok.1
        cases n with
        | zero => contradiction
        | succ n =>
          cases x with
          | node c kids =>
            cases y with
            | node u sheets =>
              simp only [validate,Bool.and_eq_true,Nat.ble_eq] at v
              simp only [aligns,Bool.and_eq_true] at w
              have eq := tags_ok (W.table_ok (numeric v.1.2) w.1)
              exact path_inj sz (facts v.1.2 v.1.1).1.sizes (first.trans eq)
      · right
        exact ih (fun z hz => valid z (List.mem_cons_of_mem _ hz)) ok.2 later

theorem take_input {kids : Marks} {u : Allowed} {p : Path}
    (recog : Recognizes kids [] u) (sz : Cut.Sizes p) :
    Recognizes kids p (tails (p.map encode) u) := by
  intro t st mem
  have ok : Cut.Sizes (p++t) := by
    intro v hv
    exact (List.mem_append.mp hv).elim (sz v) (st v)
  exact recog (p++t) ok (by rw [List.map_append]; exact mem_tails.mp mem)

theorem both_match {α β : Type} {f g : α → β → Bool} {xs : List α} {ys : List β}
    (h : both f xs ys = true) (v : both g xs ys = true) {x : α} (mem : x ∈ xs) :
    ∃ y, f x y = true ∧ g x y = true := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons t ts ih =>
    cases ys with
    | nil => contradiction
    | cons z zs =>
      rw [both,Bool.and_eq_true] at h v
      rcases List.mem_cons.mp mem with rfl|p
      · exact ⟨z,h.1,v.1⟩
      · exact ih h.2 v.2 p

#print axioms tags_ok
#print axioms payload
#print axioms take_input
#print axioms both_match
end CoverToChains.Concrete.Replay
