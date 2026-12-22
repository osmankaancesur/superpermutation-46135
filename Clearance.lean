import Offers
import ReadSheet

/-! One-sided correctness of a collision certificate on either side
    of a mark. All previous arm rows are stored in original orientation,
    even if the arm is followed towards the left. -/
namespace CoverToChains.Concrete.W
open S8Blue S8Blue.Words S8Blue.Walk SuperpermLowerBounds Hunter PreimageChain IntervalBound
open IntervalBound.Traversal
open Cut40 (digits unpack)
open CoverToChains.Concrete.Blue

def decode (m : Source) := mark m.code
def listOf (M : Stack) := M.map decode
def Read (M : Stack) := ∀ m ∈ M, Matches m.code m.data (decode m)
def Proper (M : Stack) := ∀ m ∈ M, decode m ≠ [] ∧ Cut.Sizes (decode m)

noncomputable def close (b : Bool) (x : R) := if b then x.lastEntry else x.entry
noncomputable def far (b : Bool) (x : R) := if b then x.entry else x.lastEntry

theorem blocks {x : R} {i : Nat} (hi : i < x.len) :
    tau2V^[i] x.entry ∈ x.entries :=
  List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩

theorem backturn {x : R} (size : x.len ≤ 7) {i : Nat} (hi : i < x.len) :
    tau2V^[7-i] x.lastEntry = tau2V^[x.len-1-i] x.entry := by
  change tau2V^[7-i] (tau2V^[x.len-1] x.entry) = _
  rw [← Function.iterate_add_apply,show 7-i+(x.len-1) = x.len-1-i+7 by omega,
      Function.iterate_add_apply]
  have period : tau2V^[7] x.entry = x.entry := tau2V_period (k:=8) (by decide) _
  rw [period]

theorem towards_mem (b : Bool) {x : R} (size : x.len ≤ 7) {i : Nat} (hi : i < x.len) :
    ∃ v ∈ x.entries, towards b (vertexCode (close b x)) i = vertexCode v := by
  cases b with
  | false => exact ⟨_,blocks hi,turn_ok (i:=i) _ (by omega)⟩
  | true =>
    refine ⟨_,blocks (x:=x) (i:=x.len-1-i) (by omega),?_⟩
    change turn (vertexCode x.lastEntry) (7-i) = _
    rw [turn_ok _ (by omega),backturn size hi]

theorem shift_ok (b : Bool) (x : R) (size : 1 ≤ x.len ∧ x.len ≤ 7) :
    shift b (vertexCode (close b x)) x.len = vertexCode (far b x) := by
  cases b with
  | false => exact turn_ok (i:=x.len-1) _ (by omega)
  | true =>
    change turn (vertexCode x.lastEntry) (7-(x.len-1)) = vertexCode x.entry
    rw [turn_ok _ (by omega),backturn size.2 (by omega),Nat.sub_self]
    rfl

theorem truncated (n w : Nat) : digits (unpack n w) = w%16^n := by
  induction n generalizing w with
  | zero => simp [digits,unpack,Nat.mod_one]
  | succ n ih =>
    rw [unpack,digits,ih,Nat.pow_succ']
    have a := Nat.mod_add_div (w%(16*16^n)) 16
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),Nat.mod_mul_right_div_self] at a
    exact a

variable {M : Stack} {p : Path} {x : R} {d j idx : Nat}

theorem referenced (read : Read M) (sz : Cut.Sizes p)
    (bound : j < (reference M (Cut.store p) d idx).2) :
    ∃ y : R, (y ∈ p ∨ y ∈ (listOf M).flatten) ∧ j < y.len ∧
      (reference M (Cut.store p) d idx).1 = vertexCode y.entry := by
  unfold reference at bound ⊢
  split
  · rename_i e
    rw [if_pos e] at bound
    rcases Cut.look sz idx with a|⟨y,hy,b,c⟩
    · change j < Cut40.width _ at bound
      omega
    change j < Cut40.width _ at bound
    refine ⟨y,.inl hy,by omega,?_⟩
    rw [vertexCode,← c,Cut40.word,truncated]
    rfl
  · rename_i e
    rw [if_neg e] at bound
    cases hk : M[d]? with
    | none => simp [hk] at bound
    | some m =>
      have mem := List.mem_of_getElem? hk
      obtain ⟨len,ids⟩ := read _ mem
      rw [hk] at bound
      dsimp only at bound ⊢
      split
      · rename_i good
        rw [if_pos good] at bound
        have h : idx < (decode m).length := by omega
        obtain ⟨u,v⟩ := ids idx h
        exact ⟨_,.inr (List.mem_flatten.mpr
          ⟨_,List.mem_map_of_mem (f:=decode) mem,List.getElem_mem h⟩),by rw [v]; exact bound,u⟩
      · rename_i bad
        simp [bad] at bound

def Avoids (M : Stack) (p : Path) (x : R) :=
    ∀ y, y ∈ p ∨ y ∈ (listOf M).flatten →
    ∀ a ∈ x.entries, ∀ b ∈ y.entries, apart a b

theorem room_ok {e : Context} (read : Read e.marks) (sz : Cut.Sizes p)
    (size : x.len ≤ 7) (free : Avoids e.marks p x) (hint : Nat) :
    x.len ≤ room e (Cut.store p) (vertexCode (close e.back x)) hint := by
  simp only [room]
  split
  · rename_i hit
    obtain ⟨_,j,eq⟩ := hit
    by_contra! small
    obtain ⟨y,mem,lt,word⟩ := referenced read sz j
    obtain ⟨v,hv,u⟩ := towards_mem e.back size small
    rw [word,turn_ok _ (by omega),u] at eq
    exact code_rot_eq (by omega) eq (free _ mem _ hv _ (blocks lt))
  · exact size

#print axioms referenced
#print axioms room_ok
end CoverToChains.Concrete.W
