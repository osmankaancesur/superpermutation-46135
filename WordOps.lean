import Blueprint
import Layer

/-! Packed operations on the eight symbols. A code holds 8 nibbles,
    least significant first, containing the numbers 1 to 8. -/
namespace S8Blue.Words

abbrev wbase : Nat := 4294967296
abbrev seven : Nat := 268435456

def rotate (w i : Nat) :=
  let p := 16^i
  w/p + (w%p)*16^(8-i)

def turn (w i : Nat) :=
  let low := w%seven
  let p := 16^i
  low/p + (low%p)*16^(7-i) + seven*(w/seven)

def shuffle (w k : Nat) :=
  let a := w%16
  let b := w/16%16
  let c := w/256%16
  match k with
  | 0 => a+16*(c+16*b)
  | 1 => b+16*(a+16*c)
  | 2 => b+16*(c+16*a)
  | 3 => c+16*(a+16*b)
  | _ => c+16*(b+16*a)

def forward (w k : Nat) :=
  let e := rotate w 7
  e/4096 + 1048576 * shuffle e k

def backward (w k : Nat) :=
  let e := shuffle (w/1048576) k + 4096 * (w%1048576)
  rotate e 1

def atRow (t i : Nat) := (t >>> (32*i)) % wbase
def lane (s i : Nat) := s >>> (6*i)

def goodLink (s t i : Nat) :=
  let z := lane s i
  let last := turn (atRow t i) (6-z%8)
  Nat.beq (forward last ((z/8)%8)) (atRow t (i+1))

def allLinks (s t : Nat) : Nat → Bool
  | 0 => true
  | i+1 => goodLink s t i && allLinks s t i

def header (w : Nat) :=
  w == 2271560481 || (Cut40.unpack 8 w).isPerm [1,2,3,4,5,6,7,8]

def verified (c t : Nat) :=
  Nat.beq (atRow t 0) (first c) && header (first c) &&
  allLinks (instructions c) t (rowCount c - 1)

#print axioms allLinks
end S8Blue.Words
