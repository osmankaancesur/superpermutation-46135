import Fields
namespace S8Blue
open Lanes
set_option maxRecDepth 4096

/-- Consequences needed to recover the row scores of the path. -/
structure Numeric (a b T n h s : Nat) : Prop where
  pos : 0 < T
  nonempty : 0 < n
  last : b*h+T ≤ a*n
  total : count s n = h
  legal : ∀ i < n, raw s i ≤ 6 ∧ raw (s/8) i ≤ 4
  bounds : ∀ i < n-1, let x := a*(i+1); let y := b*count s (i+1)
    x < y+T ∧ y+(a*n-b*h-T) < x

variable {a b last T n h s r k : Nat}

theorem strip_below {v : Nat} (ok : below (strip s r) 0 v K = true)
    (vle : v ≤ 7) (hk : k < K) : raw s (5*k+r) < v := by
  have small : ∀ j < K, digit (strip s r) j ≤ 100000000 := by
    intro j hj
    rw [strip_at s r hj]
    exact Nat.le_trans (raw_bound _ _) (by decide)
  have e := below_at small (by simp [digit]) (by omega : v ≤ 100000000) ok hk hk
  rw [strip_at s r hk,show digit 0 k = 0 by simp [digit],Nat.zero_add] at e
  exact e

theorem column_at (ha : a ≤ 10000) (hb : b ≤ 22000)
    (hl : last ≤ 3800000) (ht : T ≤ last) (hr : r < 5) (hk : k < K)
    (ok : column a b T last n s r = true) (hi : 5*k+r < n-1) :
    let x := a*(5*k+r+1)
    let y := b*count s (5*k+r+1)
    x < y+T ∧ y+(last-T) < x := by
  simp only [column,Bool.and_eq_true] at ok
  have sb : last-T < B := by unfold B; omega
  have small_a (j : Nat) (hj : j < K) : a*(5*j+r+1) ≤ 3800000 :=
    Nat.le_trans (Nat.mul_le_mul ha (show 5*j+r+1 ≤ 380 by unfold K at hj; omega)) (by decide)
  have small_b (j : Nat) (hj : j < K) : b*count s (5*j+r+1) ≤ 58520000 := by
    have e := count_bound s (5*j+r+1)
    exact Nat.le_trans (Nat.mul_le_mul hb (show count s (5*j+r+1) ≤ 2660 by
      unfold K at hj; omega)) (by decide)
  have px (j : Nat) (hj : j < K) :
      digit (a*number r) j = a*(5*j+r+1) := by
    rw [Lanes.mul,number_at hr hj]
    intro i hi
    rw [number_at hr (by omega)]
    exact Nat.lt_of_le_of_lt (small_a i (by omega)) (by decide)
  have py (j : Nat) (hj : j < K) :
      digit (b*partialH s r) j = b*count s (5*j+r+1) := by
    rw [Lanes.mul,partial_at _ hr hj]
    intro i hi
    rw [partial_at _ hr (by omega)]
    exact Nat.lt_of_le_of_lt (small_b i (by omega)) (by decide)
  have pz (j : Nat) (hj : j < K) :
      digit (b*partialH s r+(last-T)*ones K) j = b*count s (5*j+r+1)+(last-T) := by
    rw [Lanes.add,py _ hj,spread sb hj]
    intro i hi
    rw [py i (by omega),spread sb (by omega)]
    have := small_b i (by omega)
    unfold B; omega
  have hx (j : Nat) (hj : j < K) : digit (a*number r) j ≤ 100000000 := by
    rw [px _ hj]; exact Nat.le_trans (small_a _ hj) (by decide)
  have hy (j : Nat) (hj : j < K) : digit (b*partialH s r) j ≤ 100000000 := by
    rw [py _ hj]; exact Nat.le_trans (small_b _ hj) (by decide)
  have hz (j : Nat) (hj : j < K) :
      digit (b*partialH s r+(last-T)*ones K) j ≤ 100000000 := by
    rw [pz _ hj]; have := small_b j hj; omega
  have hv : k < (n-1+4-r)/5 := by omega
  have a1 := below_at hx hy (by omega : T ≤ 100000000) ok.1.2 hv hk
  have a2 := below_at hz hx (by decide : 0 ≤ 100000000) ok.2 hv hk
  rw [px _ hk,py _ hk] at a1
  rw [px _ hk,pz _ hk,Nat.add_zero] at a2
  exact ⟨a1,a2⟩

theorem numeric (ok : check a b T n h s = true) : Numeric a b T n h s := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,List.all_eq_true,
    List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨pos,final⟩,ha⟩,hb⟩,ne⟩,size⟩,total⟩,cols⟩ := ok
  have hk : (n-1)/5 < K := by unfold K; omega
  rw [partial_at _ (by omega) hk,show 5*((n-1)/5)+(n-1)%5+1 = n by omega] at total
  refine ⟨pos,ne,by omega,total,?_,?_⟩
  · intro i hi
    have h1 : i/5 < K := by unfold K; omega
    have h2 := cols (i%5) (by omega)
    simp only [column,Bool.and_eq_true] at h2
    have p := strip_below h2.1.1.1 (by decide) h1
    have q := strip_below h2.1.1.2 (by decide) h1
    rw [show 5*(i/5)+i%5 = i by omega] at p q
    exact ⟨Nat.le_of_lt_succ p,Nat.le_of_lt_succ q⟩
  · intro i hi
    have m : a*n ≤ 3800000 := Nat.le_trans (Nat.mul_le_mul ha size) (by decide)
    have h1 : i/5 < K := by unfold K; omega
    have h2 : i%5 < 5 := by omega
    have p := column_at ha hb (by omega) final h2 h1 (cols _ h2) (by omega)
    rw [show 5*(i/5)+i%5 = i by omega] at p
    exact p

#print axioms numeric
end S8Blue
