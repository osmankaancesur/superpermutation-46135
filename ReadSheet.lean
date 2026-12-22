import MoveFacts

/-! A checked sheet can be indexed directly at any row. -/
namespace CoverToChains.Concrete.W
open S8Blue S8Blue.Words SuperpermLowerBounds Hunter PreimageChain IntervalBound
open Cut40 (digits unpack)
open CoverToChains.Concrete.Blue

theorem nibble (n w : Nat) (hw : w < 16^n) : digits (unpack n w) = w := by
  induction n generalizing w with
  | zero => simp [unpack,digits]; simp at hw; omega
  | succ n ih =>
    have h : w / 16 < 16^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      rw [← Nat.pow_succ]; exact hw)
    rw [unpack,digits,ih _ h,Nat.mod_add_div]

theorem header_ok {w : Nat} (h : header w = true) (lt : w < wbase) :
    vertexCode (vertex (unpack 8 w)) = w := by
  have p : (unpack 8 w).Perm (idWord 8) := by
    simp only [header,Bool.or_eq_true,beq_iff_eq,List.isPerm_iff] at h
    rcases h with rfl|h
    · decide +kernel
    exact h
  let v : Vtx 8 := ⟨unpack 8 w,(idWord_isPermWord 8).perm p.symm⟩
  change vertexCode ((asVertex v.val).getD _) = w
  rw [asVertex_val]
  exact nibble 8 w lt

theorem lane_next (s i : Nat) : lane (s/64) i = lane s (i+1) := by
  unfold lane
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    Nat.mul_succ,Nat.add_comm (6*i),Nat.pow_add]

theorem all_links {s t n : Nat} (ok : allLinks s t n = true) (i : Nat) (h : i < n) :
    goodLink s t i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLinks,Bool.and_eq_true] at ok
    by_cases eq : i = n
    · exact eq.symm ▸ ok.1
    exact ih ok.2 (by omega)

variable {s t n h c : Nat}

theorem extent (legal : LegalCode s n) (tot : count s n = h) (v : Vtx 8)
    (i : Nat) (hi : i < (buildMark n h s v).length) :
    (buildMark n h s v)[i].len = 7 - raw s i := by
  induction n generalizing s h v i with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨a,_,q⟩ := row_at legal tot
    cases i with
    | zero =>
      simp only [buildMark,List.getElem_cons_zero,a,raw,Nat.mul_zero,Nat.shiftRight_zero]
    | succ i =>
      simp only [buildMark,List.getElem_cons_succ]
      rw [← raw_next]
      exact ih (drop_code legal) q _ i _

theorem sequential (s n h : Nat) (v : Vtx 8) (i : Nat)
    (hi : i+1 < (buildMark n h s v).length) :
    (buildMark n h s v)[i+1].entry =
      nextVertex ((buildMark n h s v)[i]'(by omega)) (lane s i) := by
  induction n generalizing s h v i with
  | zero => contradiction
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => contradiction
      | succ n => rfl
    | succ i =>
      simp only [buildMark,List.getElem_cons_succ]
      rw [← lane_next]
      exact ih _ _ _ _ _

theorem head_entry (n h s : Nat) (v : Vtx 8) (hi : 0 < (buildMark n h s v).length) :
    v = (buildMark n h s v)[0].entry := by
  cases n with
  | zero => contradiction
  | succ => rfl

def Matches (c t : Nat) (p : Path) : Prop :=
  p.length = rowCount c ∧ ∀ i (hi : i < p.length),
    atRow t i = vertexCode p[i].entry ∧ p[i].len = 7-raw (instructions c) i

theorem table_ok {a b T : Nat} (num : Numeric a b T (rowCount c) (lost c) (instructions c))
    (ok : Words.verified c t = true) : Matches c t (mark c) := by
  simp only [Words.verified,Bool.and_eq_true,Nat.beq_eq] at ok
  let v := vertex (unpack 8 (first c))
  have fit := fit_code num.legal
  rw [num.total] at fit
  have sz : (mark c).length = rowCount c := (dimensions fit _ v).1
  refine ⟨sz,?_⟩
  intro i hi
  refine ⟨?_,extent num.legal num.total v i hi⟩
  induction i with
  | zero =>
    rw [ok.1.1,← header_ok ok.1.2 (Nat.mod_lt _ (by decide))]
    exact congrArg vertexCode (head_entry (rowCount c) (lost c) (instructions c) v hi)
  | succ i ih =>
    have ix : i < (mark c).length := by omega
    have eq := all_links ok.2 i (by omega)
    simp only [goodLink,Nat.beq_eq,ih ix] at eq
    have ln : (mark c)[i].len = 7-raw (instructions c) i := extent num.legal num.total v i ix
    have l := (num.legal i (by omega)).1
    have k : 6-lane (instructions c) i % 8 = (mark c)[i].len-1 := by
      change 6-raw (instructions c) i = _
      omega
    have valid : (lane (instructions c) i/8)%8 ≤ 4 := by
      have u := (num.legal i (by omega)).2
      simp only [raw,lane,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul] at *
      rwa [Nat.mul_comm (2^(6*i))]
    have τ : (mark c)[i].len-1 ≤ 7 := by omega
    rw [k,turn_ok _ τ] at eq
    change forward (vertexCode (mark c)[i].lastEntry) _ = _ at eq
    rw [forward_typed _ _ valid] at eq
    rw [← eq]
    exact congrArg vertexCode (sequential (instructions c) (rowCount c) (lost c) v i hi).symm

#print axioms header_ok
#print axioms table_ok
end CoverToChains.Concrete.W
