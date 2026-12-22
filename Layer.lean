import Std

/-! A kernel-oriented cut of the root search after forty rows.
    An untrusted hint may shorten the seven widths of one candidate
    only by exhibiting two equal circular orders. There is no hash table,
    bit-numbering convention or imported list of permutations. -/
namespace Cut40

abbrev Word := List Nat

/-- The newest row is in the low nine hexadecimal digits of the history.
    The width is its low digit. The two low bytes of a state, outside the
    history, are the least positive prefix score and the current score. -/
def digits : Word → Nat
  | [] => 0
  | a :: t => a + 16 * digits t

def unpack : Nat → Nat → Word
  | 0, _ => []
  | k+1, w => w % 16 :: unpack k (w / 16)

def push (p : Nat) (w : Word) (l : Nat) := l + 16 * (digits w + 4294967296 * p)
def dropRow (p : Nat) := p / 68719476736
def width (p : Nat) := p % 16
def word (p : Nat) := unpack 8 (p / 16)
def state (p z m : Nat) := z + 256 * (m + 256 * p)
def history (s : Nat) := s / 65536
def score (s : Nat) := s % 256
def low (s : Nat) := s / 256 % 256
def beginState := state (push 0 [1,2,3,4,5,6,7,8] 7) 5 5

def rot (w : Word) (k : Nat) := w.drop k ++ w.take k
def turn : Word → Word
  | a::b::c::d::e::f::g::h::[] => [b,c,d,e,f,g,a,h]
  | w => w

def block (w : Word) : Nat → Word
  | 0 => w
  | k+1 => turn (block w k)

def five : Word → List Word
  | a::b::c::t => [t ++ [a,c,b],t ++ [b,a,c],t ++ [b,c,a],t ++ [c,a,b],t ++ [c,b,a]]
  | _ => []

def targets (p : Nat) := five (rot (block (word p) (width p - 1)) 7)

/-- A 15-bit lane contains new block i, old block j, rotation r,
    and distance d (0 = newest row) in fields of 3,3,3,6 bits.
    A missing or false witness leaves all seven possibilities open. -/
def limit (p : Nat) (w : Word) (hint : Nat) : Nat :=
  let i := hint % 8
  let j := hint / 8 % 8
  let r := hint / 64 % 8
  let prev := p >>> (36 * (hint / 512 % 64))
  if i < 7 ∧ j < width prev ∧
    rot (block w i) r = block (word prev) j then i else 7

def children (s : Nat) (w : Word) (h : Nat) : List Nat :=
  (List.range (limit (history s) w h)).filterMap fun i =>
    let v := score s + 5 - 11 * (7 - (i+1))
    if v = 0 then none else
      some (state (push (history s) w (i+1)) v (min (low s) v))

def step (s h : Nat) : List Nat :=
  (targets (history s)).zipIdx.flatMap fun t => children s t.1 (h >>> (15*t.2))

def expand : List Nat → List Nat → List Nat
  | [], _ => []
  | s::ss, h => step s (h.headD 0) ++ expand ss h.tail

def test (src dst hints : List Nat) : Bool :=
  dst.all (fun s => Nat.ble (score s) 71) && (expand src hints == dst)

/-- A layer certificate has no uniqueness or minimality requirements.
    Extra jobs cannot conceal a missing legal continuation. -/
structure Layer (src dst : List Nat) : Prop where
  cover : ∀ s ∈ src, ∃ h, ∀ u ∈ step s h, u ∈ dst ∧ score u ≤ 71

theorem checked (src dst hints : List Nat) (ok : test src dst hints = true) :
    Layer src dst := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,Nat.ble_eq,beq_iff_eq] at ok
  have mem : ∀ s ∈ src, ∃ h, ∀ u ∈ step s h, u ∈ expand src hints := by
    clear ok
    induction src generalizing hints with
    | nil => simp
    | cons a t ih =>
      intro s hs
      rw [expand]
      rcases List.mem_cons.mp hs with rfl|ht
      · exact ⟨_, fun _ hu => List.mem_append_left _ hu⟩
      obtain ⟨k,hk⟩ := ih hints.tail s ht
      exact ⟨k, fun _ hu => List.mem_append_right _ (hk _ hu)⟩
  rw [ok.2] at mem
  constructor
  intro s hs
  obtain ⟨k,hk⟩ := mem s hs
  exact ⟨k,fun u hu => ⟨hk u hu,ok.1 u (hk u hu)⟩⟩

theorem Layer.append {a b c d : List Nat} (p : Layer a b) (q : Layer c d) :
    Layer (a ++ c) (b ++ d) := by
  constructor
  intro s hs
  rcases List.mem_append.mp hs with hm|hm
  · obtain ⟨h,k⟩ := p.cover s hm
    exact ⟨h,fun u hu => ⟨List.mem_append_left _ (k u hu).1,(k u hu).2⟩⟩
  · obtain ⟨h,k⟩ := q.cover s hm
    exact ⟨h,fun u hu => ⟨List.mem_append_right _ (k u hu).1,(k u hu).2⟩⟩

theorem Layer.splitAt {src dst : List Nat} (n m : Nat)
    (p : Layer (src.take n) (dst.take m)) (q : Layer (src.drop n) (dst.drop m)) :
    Layer src dst := by
  simpa only [List.take_append_drop] using p.append q

inductive Levels : Nat → List Nat → List Nat → Prop where
  | same (a) : Levels 0 a a
  | add {n a b c} (p : Levels n a b) (q : Layer b c) : Levels (n+1) a c

#print axioms checked
#print axioms Layer.append
end Cut40
