import NumericDFS

/-! Occupancy is read only at valid positions. In particular, writing
    the failure sentinel cannot turn failure back into success. -/
namespace Replay8

def points (c : Cell) := [c.i1,c.i2,c.i3,c.i4,c.i5,c.i6,c.i7]

@[simp] theorem size_fill (s : ByteArray) (i : Nat) (b : UInt8) :
    (fill s i b).size = s.size := by
  unfold fill
  split
  · rw [← ByteArray.size_data,ByteArray.data_set,Array.size_set,ByteArray.size_data]
  · rfl

@[simp] theorem size_write (s : ByteArray) (c : Cell) (b : UInt8) :
    (write s c b).size = s.size := by simp [write]

@[simp] theorem pass_write (s : ByteArray) (c : Cell) (b : UInt8) :
    pass (write s c b) = pass s := by simp [pass]

theorem read_fill (s : ByteArray) (i : Nat) (b : UInt8) (j : Nat) (h : j < s.size) :
    (fill s i b)[j]! = if j = i then b else s[j]! := by
  rw [getElem!_pos (fill s i b) j (by simpa using h),getElem!_pos s j h]
  unfold fill
  split
  · next hi =>
    change (s.data.set i b hi)[j]'(by simpa only [Array.size_set, ByteArray.size_data] using h) = if j = i then b else s.data[j]'(by simpa only [ByteArray.size_data] using h)
    rw [Array.getElem_set]
    by_cases e : j = i
    · subst j; simp
    · rw [if_neg (Ne.symm e),if_neg e]
  · next hi => simp [show j ≠ i by omega]

private theorem fuse (p q : Prop) [Decidable p] [Decidable q] (a b : UInt8) :
    (if p then a else if q then a else b) = if q ∨ p then a else b := by
  by_cases hp : p <;> simp [hp]

theorem read_write (s : ByteArray) (c : Cell) (b : UInt8) (j : Nat) (h : j < s.size) :
    (write s c b)[j]! = if j ∈ points c then b else s[j]! := by
  simp only [write,points,List.mem_cons,List.not_mem_nil,or_false]
  iterate 7 rw [read_fill _ _ _ _ (by simpa using h)]
  simp only [fuse, or_assoc]

theorem collision (s : ByteArray) (c : Cell) :
    collides s c = true ↔ ∃ i ∈ points c, test s i = true := by
  simp [collides,points,or_assoc]

theorem test_iff (s : ByteArray) (i : Nat) :
    test s i = true ↔ i < s.size ∧ s[i]! ≠ 0 := by
  unfold test
  split
  · next h => simp [h]
  · next h => simp [h]

private theorem byteext (s t : ByteArray) (h : t.size = s.size)
    (eq : ∀ i, i < s.size → t[i]! = s[i]!) : t = s := by
  apply ByteArray.ext_getElem h
  intro i hi hi'
  rw [← getElem!_pos t i hi,← getElem!_pos s i hi']
  exact eq i hi'

theorem reset {s : ByteArray} {c : Cell} (ok : collides s c = false) :
    write (write s c 1) c 0 = s := by
  refine byteext s (write (write s c 1) c 0) (by simp only [size_write]) ?_
  intro i h'
  rw [read_write (write s c 1) c 0 i (by rw [size_write]; exact h'),read_write s c 1 i h']
  by_cases mem : i ∈ points c
  · have zero : s[i]! = 0 := by
      apply Classical.byContradiction
      intro ne
      have bad := (collision s c).mpr ⟨i,mem,(test_iff s i).mpr ⟨h',ne⟩⟩
      simp [ok] at bad
    simp [mem,zero]
  · simp [mem]

set_option maxRecDepth 32768 in
theorem clear_board (i : Nat) : test emptyBoard i = false := by
  unfold test
  split
  · next hi =>
    change ((Array.replicate 5040 (0 : UInt8))[i]'(by rw [Array.size_replicate]; exact hi) != 0) = false
    rw [Array.getElem_replicate]
    rfl
  · rfl

#print axioms reset
#print axioms clear_board
end Replay8
