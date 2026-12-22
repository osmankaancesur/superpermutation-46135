import Std

/-! Parallel arithmetic in base 2^30, reduced by the kernel with
    unbounded natural-number operations. Lanes are numbered from zero,
    least significant first. Lower lanes must not carry or borrow. -/
namespace S8Blue.Lanes
abbrev B : Nat := 1073741824
abbrev guard : Nat := 536870912
abbrev bias : Nat := 268435456
abbrev K : Nat := 76
def digit (x i : Nat) := x / B^i % B
def ones (n : Nat) := (B^n-1)/(B-1)

variable {x y i k n : Nat}

theorem digit_zero (x : Nat) : digit x 0 = x%B := by simp [digit]

theorem digit_next (x i : Nat) : digit x (i+1) = digit (x/B) i := by
  simp only [digit,Nat.pow_succ',Nat.div_div_eq_div_mul]

theorem digit_and (x y i : Nat) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  have p : B^i = 2^(30*i) := by rw [Nat.pow_mul]
  unfold digit
  rw [p,← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib]
  exact Nat.and_mod_two_pow (n:=30)

theorem split (a b : Nat) (small : a < B) :
    (a+B*b)/B = b ∧ (a+B*b)%B = a := by
  rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  exact ⟨rfl,rfl⟩

theorem calc_digit (f : Nat → Nat → Nat)
    (safe : ∀ j ≤ i, let a := x/B^j; let b := y/B^j
      f a b = f (a%B) (b%B) + B*f (a/B) (b/B) ∧ f (a%B) (b%B) < B) :
    digit (f x y) i = f (digit x i) (digit y i) := by
  have move (j : Nat) (hj : j ≤ i) : f x y/B^j = f (x/B^j) (y/B^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨w,small⟩ := safe j (by omega)
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),w,
          (split _ _ small).1,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  obtain ⟨w,small⟩ := safe i (Nat.le_refl _)
  unfold digit
  rw [move _ (Nat.le_refl _),w,(split _ _ small).2]

theorem add (ok : ∀ j ≤ i, digit x j + digit y j < B) :
    digit (x+y) i = digit x i + digit y i := by
  apply calc_digit (· + ·)
  intro j hj
  refine ⟨?_,ok j hj⟩
  simp only [Nat.mul_add]
  have a := Nat.mod_add_div (x/B^j) B
  have := Nat.mod_add_div (y/B^j) B
  unfold B at * <;> omega

theorem sub (ge : y ≤ x) (ok : ∀ j ≤ i, digit y j ≤ digit x j) :
    digit (x-y) i = digit x i - digit y i := by
  apply calc_digit (· - ·)
  intro j hj
  have s := ok j hj
  unfold digit at s
  have a := Nat.mod_add_div (x/B^j) B
  have b := Nat.mod_add_div (y/B^j) B
  have c := Nat.div_le_div_right (c := B^j) ge
  have d := Nat.mod_lt (x/B^j) (by decide : 0 < B)
  dsimp only
  rw [Nat.mul_sub]
  unfold B at * <;> omega

theorem mul (ok : ∀ j ≤ i, k*digit x j < B) :
    digit (k*x) i = k*digit x i := by
  apply calc_digit (y:=0) (fun a _ => k*a)
  intro j hj
  refine ⟨?_,ok j hj⟩
  rw [Nat.mul_left_comm B k,← Nat.mul_add,Nat.mod_add_div]

theorem ones_mul (n : Nat) : ones n * (B-1) = B^n-1 := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have p : 0 < B^n := Nat.pow_pos (by decide)
    have e : B^(n+1)-1 = (B*ones n+1)*(B-1) := by
      rw [Nat.pow_succ',Nat.add_mul,Nat.mul_assoc,ih]
      unfold B at * <;> omega
    unfold ones
    rw [e,Nat.mul_div_cancel _ (by decide)]

theorem ones_succ (n : Nat) : ones (n+1) = 1+B*ones n := by
  have p : 0 < B^n := Nat.pow_pos (by decide)
  have a := ones_mul (n+1)
  have b := ones_mul n
  rw [Nat.pow_succ'] at a
  unfold B at * <;> omega

theorem digit_ones (h : i < n) : digit (ones n) i = 1 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [digit_zero,ones_succ,(split _ _ (by decide)).2]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit_next,ones_succ,(split _ _ (by decide)).1]
      exact ih (by omega)

theorem spread (small : k < B) (h : i < n) : digit (k*ones n) i = k := by
  rw [mul (by intro j hj; rw [digit_ones (by omega),Nat.mul_one]; exact small),
    digit_ones h,Nat.mul_one]

theorem digit_B (x i : Nat) : digit (B*x) (i+1) = digit x i := by
  rw [digit_next,Nat.mul_div_cancel_left _ (by decide)]

theorem low_B (x : Nat) : digit (B*x) 0 = 0 := by simp [digit]

def acc (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => acc x n + digit x n

def Small (x : Nat) : Prop := ∀ i < K, digit x i ≤ 35

theorem acc_small (s : Small x) (h : i ≤ K) : acc x i ≤ 35*i := by
  induction i with
  | zero => simp [acc]
  | succ i ih =>
    rw [acc]
    have := ih (by omega)
    have := s i (by omega)
    omega

theorem product (s : Small x) (nk : n ≤ K) (h : i < n) :
    digit (x*ones n) i = acc x (i+1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [ones_succ,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm x B]
    have ok : ∀ j ≤ i, digit x j + digit (B*(x*ones n)) j < B := by
      intro j hj
      have a := s j (by omega)
      cases j with
      | zero => rw [low_B]; unfold B; omega
      | succ j =>
        rw [digit_B,ih (by omega) (by omega)]
        have := acc_small (x:=x) (i:=j+1) s (by omega)
        unfold K B at *
        omega
    rw [add ok,acc]
    cases i with
    | zero => simp [acc,low_B]
    | succ i => rw [digit_B,ih (by omega) (by omega),Nat.add_comm]

theorem clip (x : Nat) (h : i < K) :
    digit (x % B^K) i = digit x i := by
  unfold digit
  have p : B^K = B^i * (B*B^(K-(i+1))) := by
    rw [← Nat.pow_succ',← Nat.pow_add,show i+(K-(i+1)+1) = K by omega]
  rw [p,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

def before (x : Nat) := (B*(x*ones K)) % B^K

theorem before_ok (s : Small x) (h : i < K) : digit (before x) i = acc x i := by
  unfold before
  rw [clip _ h]
  cases i with
  | zero => exact low_B _
  | succ i => rw [digit_B,product s (Nat.le_refl _) (by omega)]

def stairs := before (ones K)

theorem stairs_ok (h : i < K) : digit stairs i = i := by
  have small : Small (ones K) := fun j hj => by rw [digit_ones hj]; decide
  rw [stairs,before_ok small h]
  induction i with
  | zero => rfl
  | succ i ih => rw [acc,digit_ones (by omega),ih (by omega)]

/-- Every tested lane is strictly below 2^29. -/
def clear (x n : Nat) := Nat.beq (x &&& (guard*ones n)) 0

theorem clear_ok (ok : clear x n = true) (h : i < n) : digit x i < guard := by
  have eq := congrArg (fun t => digit t i) (Nat.beq_eq.mp ok)
  simp only [digit_and,spread (show guard < B by decide) h] at eq
  have b := congrArg (fun t => Nat.testBit t 29) eq
  rw [show digit 0 i = 0 by simp [digit]] at b
  change (digit x i &&& 2^29).testBit 29 = false at b
  simp only [Nat.testBit_and,Nat.testBit_two_pow,decide_true,Bool.and_true] at b
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at b
  have small : digit x i < 1073741824 := Nat.mod_lt _ (by decide)
  rw [show (2:Nat)^29 = 536870912 by decide] at b
  unfold guard
  omega

#print axioms product
#print axioms clear_ok
end S8Blue.Lanes
