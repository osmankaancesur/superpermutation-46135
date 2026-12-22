import Threshold

/-! Match each lane to a particular prefix of the actual instruction
    stream. The accumulator indexes the number of rows already read. -/
namespace S8Blue
set_option maxRecDepth 4096
open Lanes

def raw (s i : Nat) := (s >>> (6*i)) % 8
def count (s : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => count s i + raw s i

variable {s i n x y q r : Nat}

theorem raw_bound (s i : Nat) : raw s i ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem strip_at (s r : Nat) (h : i < K) :
    digit (strip s r) i = raw s (5*i+r) := by
  rw [strip,digit_and,spread (by decide) h,
    show (7:Nat) = 2^3-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have p : B^i = 2^(30*i) := by rw [Nat.pow_mul]
  unfold raw digit
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^3 ∣ B),Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,p,← Nat.pow_add,Nat.shiftRight_eq_div_pow,
    show 6*r+30*i = 6*(5*i+r) by omega]

theorem within_bound (s : Nat) (hr : r ≤ 5) (h : i < K) :
    digit (within s r) i ≤ 7*r := by
  induction r generalizing i with
  | zero => simp [within,digit]
  | succ r ih =>
    have ok : ∀ j ≤ i, digit (within s r) j + digit (strip s r) j < B := by
      intro j hj
      rw [strip_at _ _ (by omega)]
      have a := ih (i:=j) (by omega) (by omega)
      have b := raw_bound s (5*j+r)
      unfold B; omega
    rw [within,Lanes.add ok,strip_at _ _ h]
    have a := ih (i:=i) (by omega) h
    have b := raw_bound s (5*i+r)
    omega

theorem within_at (s : Nat) (hr : r ≤ 5) (h : i < K) :
    count s (5*i) + digit (within s r) i = count s (5*i+r) := by
  induction r with
  | zero => simp [within,digit]
  | succ r ih =>
    have ok : ∀ j ≤ i, digit (within s r) j + digit (strip s r) j < B := by
      intro j hj
      rw [strip_at _ _ (by omega)]
      have := within_bound (r:=r) (i:=j) s (by omega) (by omega)
      have := raw_bound s (5*j+r)
      unfold B; omega
    rw [within,Lanes.add ok,strip_at _ _ h,← Nat.add_assoc,ih (by omega),Nat.add_succ,count]

theorem small (s : Nat) : Small (within s 5) :=
  fun _ h => within_bound s (Nat.le_refl _) h

theorem acc_at (s : Nat) (h : i ≤ K) :
    acc (within s 5) i = count s (5*i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [acc,ih (by omega),within_at s (Nat.le_refl _) (by omega),Nat.mul_succ]

theorem partial_at (s : Nat) (hr : r < 5) (h : i < K) :
    digit (partialH s r) i = count s (5*i+r+1) := by
  have ok : ∀ j ≤ i, digit (prior s) j + digit (within s (r+1)) j < B := by
    intro j hj
    rw [prior,before_ok (small s) (by omega)]
    have a := acc_small (i:=j) (small s) (by omega)
    have b := within_bound (r:=r+1) (i:=j) s (by omega) (by omega)
    unfold B K at *; omega
  rw [partialH,Lanes.add ok,prior,before_ok (small s) h,acc_at s (by omega),
    within_at s (by omega) h,Nat.add_succ]

theorem count_bound (s i : Nat) : count s i ≤ 7*i := by
  induction i with
  | zero => simp [count]
  | succ i ih =>
    rw [count]
    have := raw_bound s i
    omega

theorem number_at (hr : r < 5) (h : i < K) : digit (number r) i = 5*i+r+1 := by
  have bound : r+1 < B := by unfold B; omega
  have m : ∀ j ≤ i, digit (5*stairs) j = 5*j := by
    intro j hj
    rw [Lanes.mul,stairs_ok (by omega)]
    intro k hk
    rw [stairs_ok (by omega)]
    unfold K B at *; omega
  rw [number,Lanes.add,m i (by omega),spread bound h,Nat.add_assoc]
  intro j hj
  rw [m j hj,spread bound (by omega)]
  unfold B K at *; omega

theorem below_at (hx : ∀ j < K, digit x j ≤ 100000000)
    (hy : ∀ j < K, digit y j ≤ 100000000) (hq : q ≤ 100000000)
    (ok : below x y q n = true) (hi : i < n) (h : i < K) :
    digit x i < digit y i + q := by
  have b : Lanes.guard-q < B := by unfold Lanes.guard B; omega
  have e (j : Nat) (hj : j ≤ i) :
      digit (x+(Lanes.guard-q)*ones K) j = digit x j + (Lanes.guard-q) := by
    rw [Lanes.add,spread b (by omega)]
    intro k hk
    rw [spread b (by omega)]
    have := hx k (by omega)
    unfold Lanes.guard B; omega
  simp only [below,Bool.and_eq_true,Nat.ble_eq] at ok
  have a := clear_ok ok.2 hi
  have l : ∀ j ≤ i, digit y j ≤ digit (x+(Lanes.guard-q)*ones K) j := by
    intro j hj
    rw [e j hj]
    have := hy j (by omega)
    unfold Lanes.guard; omega
  rw [Lanes.sub ok.1 l,e _ (by omega)] at a
  unfold Lanes.guard at a; omega

#print axioms partial_at
#print axioms below_at
end S8Blue
