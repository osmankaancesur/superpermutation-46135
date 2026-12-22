import NumericDFS
import Walk

/-! A checked finite-memory relaxation of the root scan. Each state
    records a normalized suffix. Its first incoming seam is forgotten.
    The checker may omit an extension only on a witnessed collision.
    Other edges must have a sufficiently cheap entry in the sorted menu,
    and their destination must actually be a suffix. -/
namespace Replay8.Guide
open S8Blue.Words
open S8Blue.Walk (room Context)

structure Profile where
  key : List Nat
  floor : Nat
  hints : Nat
  outs : List Arc
deriving Inhabited

abbrev Catalog := Array Profile
def lookup (g : Catalog) (i : Nat) := (g[i]?).getD default
def menu (g : Catalog) := g.map Profile.outs

def norm : List Nat → List Nat
  | [] => []
  | v::vs => 5*(v/5)::vs

def suffix (xs ys : List Nat) := norm (xs.drop (xs.length - ys.length)) == ys

def single (w h : Nat) := 7-h + 16*w

/-- The first component stores rows in Cut.store format and the
    second is the last block entry, in eight little-endian nibbles. -/
def extend (p : Nat × Nat) (j : Nat) : Nat × Nat :=
  let w := forward p.2 (j%5)
  let len := 7-j/5
  (len+16*(w+wbase*p.1),turn w (len-1))

def play : List Nat → Nat × Nat
  | [] => (0,0)
  | h::r =>
    let v := 2271560481
    r.foldl extend (single v (h/5),turn v (7-h/5-1))

def side : Context := ⟨5,11,71,false,[]⟩

def capacity (p : Profile) (k : Nat) :=
  let r := play p.key
  room side r.1 (forward r.2 k) (p.hints >>> (24*k))

def ordered : Nat → List Arc → Bool
  | _,[] => true
  | n,e::l => Nat.ble n e.need && ordered e.need l

def admits (g : Catalog) (p : Profile) (k h : Nat) (e : Arc) : Bool :=
  let r := lookup g e.q
  let need := 11*h + r.floor - 5
  Nat.beq e.slot (7*k+h) && Nat.ble (e.q+1) g.size &&
    Nat.ble e.need (max 1 need) && Nat.ble p.floor (max 1 need) &&
    suffix (p.key ++ [5*h+k]) r.key

def check (g : Catalog) (p : Profile) :=
  !p.key.isEmpty && Nat.ble p.floor 72 && ordered 0 p.outs &&
  (List.range 5).all fun k =>
    (List.range (capacity p k)).all fun i =>
      p.outs.any (admits g p k (6-i))

def starts (g : Catalog) :=
  Nat.ble 7 g.size && (List.range 7).all fun h => (lookup g h).key == [5*h]

def passes (g : Catalog) (xs : List Profile) := xs.all (check g)

def verified (g : Catalog) := starts g && passes g g.toList

def arc (v : Nat) : Arc := ⟨v%64,v/64%4096,v/262144⟩
def profile (key : List Nat) (low hints : Nat) (xs : List Nat) : Profile :=
  ⟨key,low,hints,xs.map arc⟩

#print axioms check
#print axioms verified
end Replay8.Guide
