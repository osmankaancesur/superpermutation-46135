import GuideRoom
import MenuLaw

/-! The inductive invariant for score-based pruning. A suffix with
    score below its label may still be a legal path. The inequality
    only promises that it cannot precede a first threshold crossing. -/
namespace CoverToChains.Concrete.Replay
open Replay8 Replay8.Guide SuperpermLowerBounds Hunter PreimageChain
open IntervalBound IntervalBound.Traversal

structure Policy (a b G : Nat) where
  arcs : Menu
  fits : Path → Nat → Prop
  floor : Nat → Nat
  ceiling : ∀ {p q}, fits p q → floor q ≤ G+1
  advance : ∀ {p q x y k z} {M : S8Blue.Walk.Stack},
    fits p q → Cut.Sizes p → p.getLast? = some y → Port y x k →
    1 ≤ x.len ∧ x.len ≤ 7 → W.Avoids M p x → 0 < z →
    0 < z+a-b*(7-x.len) →
    ∃ e : Arc, e.slot = 7*k+(7-x.len) ∧ fits (p++[x]) e.q ∧
      (floor e.q ≤ z+a-b*(7-x.len) →
        floor q ≤ z ∧ e ∈ active z (Replay8.choices arcs q))

def unrestricted (a b G : Nat) : Policy a b G where
  arcs := freeMenu a b
  fits := fun _ q => q = 0
  floor := fun _ => 1
  ceiling := fun _ => Nat.succ_pos _
  advance := by
    intro p q x y k z M h _ _ move sz _ pos live
    subst q
    exact ⟨⟨7*k+(7-x.len),0,1+b*(7-x.len)-a⟩,rfl,rfl,fun _ =>
      ⟨pos,free_arc move.lt (by omega : 7-x.len < 7) live⟩⟩

variable {g : Catalog} {q : Nat}

theorem looked (valid : q < g.size) : lookup g q = g[q] := by
  simp [lookup,valid]

theorem offered (valid : q < g.size) :
    Replay8.choices (menu g) q = (lookup g q).outs := by
  simp [Replay8.choices,menu,looked valid,valid]

theorem listed_ok (h : Guide.verified g = true) (valid : q < g.size) :
    check g (lookup g q) = true := by
  rw [looked valid]
  have yes : g.toList.all (check g) = true := (Bool.and_eq_true_iff.mp h).2
  exact List.all_eq_true.mp yes _ (List.mem_iff_getElem?.mpr ⟨q,by simp [valid]⟩)

theorem limits {r : Profile} (h : check g r = true) :
    r.key ≠ [] ∧ r.floor ≤ 72 ∧ ordered 0 r.outs = true := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',
    Nat.ble_eq] at h
  refine ⟨?_,h.1.1.2,h.1.2⟩
  intro eq
  have w := h.1.1.1
  rw [eq] at w
  contradiction

def Fits (g : Catalog) (p : Path) (q : Nat) : Prop :=
  q < g.size ∧ Tracks p (lookup g q).key

theorem begins {p : Path} {y : R} (h : Guide.verified g = true)
    (sz : 1 ≤ y.len) (last : p.getLast? = some y) : Fits g p (7-y.len) := by
  have start := (Bool.and_eq_true_iff.mp h).1
  have lo : 7-y.len < 7 := by omega
  simp only [starts,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at start
  exact ⟨by omega,by rw [start.2 _ lo]; exact last_tracks last⟩

theorem advance_root (h : Guide.verified g = true) {p : Path} {x y : R}
    {k z : Nat} {M : S8Blue.Walk.Stack} (fits : Fits g p q)
    (sz : Cut.Sizes p) (last : p.getLast? = some y) (step : Port y x k)
    (sx : 1 ≤ x.len ∧ x.len ≤ 7) (no : W.Avoids M p x) (pos : 0 < z)
    (live : 0 < z+5-11*(7-x.len)) :
    ∃ e : Arc, e.slot = 7*k+(7-x.len) ∧ Fits g (p++[x]) e.q ∧
      ((lookup g e.q).floor ≤ z+5-11*(7-x.len) →
        (lookup g q).floor ≤ z ∧ e ∈ active z (Replay8.choices (menu g) q)) := by
  have ok := listed_ok h fits.1
  have sort := (limits ok).2.2
  have room := capacity_ok fits.2 sz last step sx.2 no
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true] at ok
  obtain ⟨e,mem,rule⟩ := ok.2 k step.lt (x.len-1) (by omega)
  rw [show 6-(x.len-1) = 7-x.len by omega] at rule
  simp only [admits,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at rule
  obtain ⟨⟨⟨⟨loc,valid⟩,cost⟩,bound⟩,suf⟩ := rule
  have lt : e.q < g.size := valid
  have ne := (limits (listed_ok h lt)).1
  refine ⟨e,loc,⟨lt,(fits.2.snoc last step).suffix_of suf ne⟩,?_⟩
  intro next
  have enough : max 1 (11*(7-x.len)+(lookup g e.q).floor-5) ≤ z := by omega
  rw [offered fits.1]
  exact ⟨Nat.le_trans bound enough,available sort mem (Nat.le_trans cost enough)⟩

def guided (h : Guide.verified g = true) : Policy 5 11 71 where
  arcs := menu g
  fits := Fits g
  floor := fun q => (lookup g q).floor
  ceiling := fun fit => (limits (listed_ok h fit.1)).2.1
  advance := advance_root h

#print axioms begins
#print axioms advance_root
#print axioms guided
#print axioms unrestricted
end CoverToChains.Concrete.Replay
