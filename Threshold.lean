import Blueprint
import Lanes

/-! Check the first-hit inequalities on the codes of the fixed forest
    without loading a table of partial sums. Five consecutive instructions
    occupy a 30-bit lane. For each of the five possible offsets, all
    groups of the mark are checked by the same operations on naturals. -/
namespace S8Blue
open Lanes

def strip (s r : Nat) := (s >>> (6*r)) &&& (7*ones K)

def within (s : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => within s r + strip s r

def prior (s : Nat) := before (within s 5)
def partialH (s r : Nat) := prior s + within s (r+1)

def number (r : Nat) := 5*stairs + (r+1)*ones K

/-- Check x[j] < y[j]+q on j < n by a bias in each lane. -/
def below (x y q n : Nat) : Bool :=
  let p := x+(guard-q)*ones K
  Nat.ble y p && clear (p-y) n

def column (a b T last n s r : Nat) : Bool :=
  let times := (n-1+4-r)/5
  let x := a * number r
  let y := b * partialH s r
  below (strip s r) 0 7 K && below (strip (s/8) r) 0 5 K &&
  below x y T times && below (y+(last-T)*ones K) x 0 times

def check (a b T n h s : Nat) : Bool :=
  let last := a*n-b*h
  Nat.ble 1 T && Nat.ble T last && Nat.ble a 10000 && Nat.ble b 22000 &&
  Nat.ble 1 n && Nat.ble n 380 &&
  Nat.beq (digit (partialH s ((n-1)%5)) ((n-1)/5)) h &&
  (List.range 5).all (column a b T last n s)

def hit (a b T c : Nat) :=
  check a b T (rowCount c) (lost c) (instructions c)

def validate : Nat → Nat → Nat → Nat → Nat → Spec → Bool
  | 0,_,_,_,_,_ => false
  | n+1,a,b,t,budget,.node c kids =>
    Nat.ble (lost c) budget && hit a b t c &&
      kids.all (validate n (scale c) (coef c) (7*coef c-scale c+1) (budget-lost c))

def headStart : Spec → Bool
  | .node c _ => Nat.beq (first c) 2271560481 && Nat.ble 41 (rowCount c)

def tested (t : Spec) := headStart t && validate 3 5 11 72 343 t
def scores (ts : List Spec) := ts.all tested

theorem combine {a b : List Spec} (h : scores a = true) (k : scores b = true) :
    scores (a ++ b) = true := by
  simp [scores] at *
  exact ⟨h,k⟩

#print axioms combine
end S8Blue
