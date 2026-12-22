import Std

/-! A concrete forest can be supplied to the kernel without executing a
    parser on millions of rows. Each node has a single nonnegative code,
    and an ordered list of children. All arithmetic uses unbounded Nat.
    See BlueprintSound for the interpretation as typed rows and prices. -/
namespace S8Blue

inductive Spec where
  | node (code : Nat) (children : List Spec)

def rowCount (c : Nat) := c % 1024
def lost (c : Nat) := (c >>> 10) % 1024
def coef (c : Nat) := (c >>> 20) % 65536
def scale (c : Nat) := if coef c ≤ 220 then 100 else 10000
def capG (c : Nat) := (c >>> 36) % 262144
def side (c i : Nat) := (c >>> (54+18*i)) % 262144
def first (c : Nat) := (c >>> 162) % 4294967296
def instructions (c : Nat) := c >>> 194

abbrev Fees := List (Nat × Nat)
def fees (c k : Nat) : Fees :=
  (List.range k).map fun i => (side c (2*i), side c (2*i+1))
def total (u : Fees) := (u.map (fun e => e.1+e.2)).sum

def good (c k r h : Nat) : Bool :=
  let a := scale c
  let b := coef c
  let g := capG c
  Nat.ble 1 (rowCount c) && Nat.ble (lost c) (6*rowCount c) &&
  Nat.ble 1 a && Nat.ble (a+1) b && Nat.ble (5*b) (11*a) &&
  Nat.ble (g+a) (7*b) &&
  (fees c k).all (fun t => Nat.ble t.1 g && Nat.ble t.2 g) &&
  -- ar - bh + sum(U) < 65(11a - 5b) + 7b - a
  Nat.ble (a*r + total (fees c k) + 318*b + 1) (714*a + b*h)

def audit : Nat → Nat → Nat → Nat → Spec → Bool
  | 0,_,_,_,_ => false
  | n+1,k,r,h,.node c kids =>
    let u := r + rowCount c
    let v := h + lost c
    good c (k+1) u v && kids.all (audit n (k+1) u v)

def rootOK := audit 3 0 0 0

def inspect (trees : List Spec) := trees.all rootOK

theorem append_ok {a b : List Spec} (h : inspect a = true) (k : inspect b = true) :
    inspect (a ++ b) = true := by
  simp [inspect] at *
  exact ⟨h,k⟩

/-- Count roots, nodes and directed fees in the first three levels.
    A fourth level would already cause audit to return false. -/
def nodes : Nat → Spec → Nat
  | 0,_ => 0
  | n+1,.node _ kids => 1 + (kids.map (nodes n)).sum

def sides : Nat → Nat → Spec → Nat
  | 0,_,_ => 0
  | n+1,k,.node _ kids => 2*(k+1) + (kids.map (sides n (k+1))).sum

def Checks (ts : List Spec) (r n s : Nat) : Prop :=
  inspect ts = true ∧ ts.length = r ∧ (ts.map (nodes 3)).sum = n ∧
  (ts.map (sides 3 0)).sum = s

instance (ts : List Spec) (r n s : Nat) : Decidable (Checks ts r n s) :=
  by unfold Checks; infer_instance

theorem together {a b : List Spec} {r n s r' n' s' : Nat}
    (h : Checks a r n s) (k : Checks b r' n' s') :
    Checks (a ++ b) (r+r') (n+n') (s+s') := by
  refine ⟨append_ok h.1 k.1,?_,?_,?_⟩ <;>
    simp only [List.length_append,List.map_append,List.sum_append,h.2.1,k.2.1,
      h.2.2.1,k.2.2.1,h.2.2.2,k.2.2.2]

#print axioms together
end S8Blue
