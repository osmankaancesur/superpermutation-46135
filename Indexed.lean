import Witness
import Std.Data.HashMap.Lemmas

/-! Index rows by their five-letter boundary in the direction of travel.
    The acceleration is one-sided. Unknown cycle numbers, missing inverse
    keys and non-injective boundary encodings can add work but cannot
    discard a legal move. -/
namespace CoverToChains.Concrete.Indexed
open SuperpermLowerBounds Hunter IntervalBound IntervalBound.Traversal

def labels : List (List ℕ) :=
  ((vertices.map Subtype.val).filter fun v => v.head? == some 1)
def inverse := labels.toArray
def numbers : Std.HashMap (List ℕ) ℕ := Std.HashMap.ofList labels.zipIdx

def unitMask (v : Vtx 8) : ℕ :=
  let w := cycle v
  match numbers[w]? with
  | none => 0
  | some i => if inverse[i]? = some w then 1 <<< i else 0

theorem unit_ok {v : Vtx 8} {i : ℕ} (bit : (unitMask v).testBit i = true) :
    inverse[i]? = some (cycle v) := by
  unfold unitMask at bit
  dsimp only at bit
  split at bit
  · simp at bit
  · rename_i j e
    split at bit
    · rename_i h
      simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at bit
      subst i
      exact h
    · simp at bit

def pack : List (Vtx 8) → ℕ
  | [] => 0
  | u::t => unitMask u ||| pack t

def mask (x : R) := pack (enter x)
def occupied (p : Path) := pack (p.flatMap enter)

theorem pack_append (l r : List (Vtx 8)) :
    pack (l ++ r) = pack l ||| pack r := by
  induction l with
  | nil => simp [pack]
  | cons x t ih => simp only [List.cons_append,pack,ih,Nat.or_assoc]

theorem more (p : Path) (x : R) :
    occupied (p ++ [x]) = occupied p ||| mask x := by
  simp [occupied,mask,pack_append]

theorem member_bit {l : List (Vtx 8)} {i : ℕ} (bit : (pack l).testBit i = true) :
    ∃ u ∈ l, inverse[i]? = some (cycle u) := by
  induction l with
  | nil => simp [pack] at bit
  | cons u t ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with h | h
    · exact ⟨u, by simp, unit_ok h⟩
    · obtain ⟨v,hv,e⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ hv,e⟩

theorem masks_free {l p : Path} {x : R}
    (f : untouched (build l) x = true) (g : untouched (build p) x = true) :
    (mask x &&& (occupied l ||| occupied p)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_or]
  by_cases hi : (mask x).testBit i = true
  · obtain ⟨u,hu,h⟩ := member_bit hi
    have null (s : Path) (yes : untouched (build s) x = true) :
        (occupied s).testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨v,hv,ev⟩ := member_bit e
      have mem : cycle u ∈ (s.flatMap enter).map cycle :=
        List.mem_map.mpr ⟨v,hv, Option.some.inj (ev.symm.trans h)⟩
      have ne := List.all_eq_true.mp yes u hu
      simp [build,Std.HashSet.contains_ofList,mem] at ne
    simp [null _ f,null _ g]
  · simp [hi]

/-- Collisions here merge candidate lists. No injectivity proof is needed. -/
def key (w : List ℕ) := w.foldl (fun z i => 9*z+i) 0
def left (x : R) := key (x.entry.val.take 5)
def right (x : R) := key ((leave x).val.drop 3)
def gate (back : Bool) (x : R) := if back then right x else left x
def away (back : Bool) (x : R) := if back then left x else right x

structure Cell where
  row : R
  bits : ℕ
  dest : ℕ

def cell (back : Bool) (x : R) : Cell := ⟨x,mask x,away back x⟩
abbrev Table := Std.HashMap ℕ (List Cell)
def get (t : Table) (i : ℕ) := (t[i]?).getD []
def add (back : Bool) (t : Table) (x : R) : Table :=
  let i := gate back x
  t.insert i (cell back x :: get t i)

theorem add_mem {b : Bool} {t : Table} {x : R} {i : ℕ} {c : Cell}
    (h : c ∈ get t i ∨ (i = gate b x ∧ c = cell b x)) :
    c ∈ get (CoverToChains.Concrete.Indexed.add b t x) i := by
  unfold add get
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq]
  split
  · subst i
    rcases h with h|⟨_,rfl⟩
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons_self
  · exact h.resolve_right (fun ⟨e,_⟩ => by subst i; contradiction)

theorem fold_mem (b : Bool) (x : R) (l : Path) (t : Table)
    (h : cell b x ∈ get t (gate b x) ∨ x ∈ l) :
    cell b x ∈ get (l.foldl (CoverToChains.Concrete.Indexed.add b) t) (gate b x) := by
  induction l generalizing t with
  | nil => simpa using h
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih
    rw [List.mem_cons] at h
    rcases h with old|rfl|rest
    · exact Or.inl (add_mem (Or.inl old))
    · exact Or.inl (add_mem (Or.inr ⟨rfl,rfl⟩))
    · exact Or.inr rest

def forward : Table := rowPool.foldl (CoverToChains.Concrete.Indexed.add false) ∅
def backward : Table := rowPool.foldl (CoverToChains.Concrete.Indexed.add true) ∅
def db (b : Bool) := if b then backward else forward

def candidates (b : Bool) : Option ℕ → List Cell
  | none => rowPool.map (cell b)
  | some i => get (db b) i

theorem candidates_ok {b : Bool} {x : R} {adj : Option R}
    (h : x ∈ rowPool) (k : pair b adj x = true) :
    cell b x ∈ candidates b (adj.map (away b)) := by
  cases adj with
  | none => exact List.mem_map.mpr ⟨x,h,rfl⟩
  | some y =>
    have e : away b y = gate b x := by
      cases b <;> simp [pair,links] at k
      · exact congrArg key k
      · exact congrArg key k.symm
    simp only [Option.map_some,candidates,e]
    have d : db b = rowPool.foldl (CoverToChains.Concrete.Indexed.add b) ∅ := by cases b <;> rfl
    rw [d]
    exact fold_mem b x _ _ (Or.inr h)

#print axioms masks_free
#print axioms candidates_ok
end CoverToChains.Concrete.Indexed
