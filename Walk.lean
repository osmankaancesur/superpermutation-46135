import WordOps
import Fields

/-! Kernel checker for short endpoint certificates. Each hint can
    suppress a suffix of the seven lengths only by pointing to a
    previously occupied circular order with a matching rotation. -/
namespace S8Blue.Walk
open S8Blue.Words

structure Source where
  code : Nat
  data : Nat

abbrev Stack := List Source
structure Context where
  a : Nat
  b : Nat
  G : Nat
  back : Bool
  marks : Stack

structure State where
  atEnd : Nat
  past : Nat
  z : Nat
deriving DecidableEq

def lengthAt (c i : Nat) := 7-raw (instructions c) i

def origin (e : Context) (m : Source) (u : Nat) : State :=
  let i := rowCount m.code-1
  let x := if e.back then atRow m.data 0
           else turn (atRow m.data i) (lengthAt m.code i-1)
  ⟨x,0,e.G-u⟩

/-- Fields i,j,r have three bits each. Tag 3 denotes an earlier
    arm row. Tags 0,1,2 select a mark (newest first). The remaining
    thirteen bits hold a row index or backward distance. -/
def reference (M : Stack) (past tag index : Nat) : Nat × Nat :=
  if tag = 3 then
    let p := past >>> (36*index)
    (p/16 % wbase, p%16)
  else
    match M[tag]? with
    | none => (0,0)
    | some m => if index < rowCount m.code then
        (atRow m.data index, lengthAt m.code index) else (0,0)

def towards (back : Bool) (w i : Nat) := turn w (if back then 7-i else i)

def room (e : Context) (p w h : Nat) :=
  let i := h%8
  let j := h/8%8
  let r := h/64%8
  let tag := h/512%4
  let idx := h/2048%8192
  let (old,len) := reference e.marks p tag idx
  if i < 7 ∧ j < len ∧ rotate (towards e.back w i) r = turn old j then i else 7

def port (b : Bool) (endWord k : Nat) :=
  if b then backward endWord k else forward endWord k

def shift (b : Bool) (w width : Nat) := towards b w (width-1)

def make (b : Bool) (p w width z : Nat) : State :=
  let endWord := shift b w width
  let enter := if b then endWord else w
  ⟨endWord,width + 16*(enter+wbase*p),z⟩

def moves (e : Context) (s : State) (h : Nat) : List State :=
  (List.range 5).flatMap fun k =>
    let w := port e.back s.atEnd k
    (List.range (room e s.past w (h >>> (24*k)))).filterMap fun j =>
      let z := s.z+e.a-e.b*(7-(j+1))
      if z = 0 then none else some (make e.back s.past w (j+1) z)

/-- In a successful run no call is silently abandoned. The last
    stack must be empty. Cuts between batches pass the entire stack. -/
def run (e : Context) : List Nat → List State → Option (List State)
  | [],todo => some todo
  | _::_,[] => none
  | h::hs,s::todo =>
    if s.z ≤ e.G then run e hs (moves e s h ++ todo) else none

inductive Safe (e : Context) : State → Prop
  | step (s : State) (hint : Nat) (credit : s.z ≤ e.G)
    (all : ∀ t ∈ moves e s hint, Safe e t) : Safe e s

def Done (e : Context) (l : List State) := ∀ s ∈ l, Safe e s

variable {e : Context} {u v w : List State}

def Piece (e : Context) (u v : List State) : Prop := Done e v → Done e u

theorem part (hints : List Nat) (p : run e hints u = some v) : Piece e u v := by
  intro rest
  induction hints generalizing u with
  | nil =>
    rw [run] at p
    exact Option.some.inj p ▸ rest
  | cons h hs ih =>
    cases u with
    | nil => contradiction
    | cons s t =>
      rw [run] at p
      split at p
      · rename_i ok
        have r := ih p
        intro y hy
        rcases List.mem_cons.mp hy with rfl|h'
        · exact Safe.step _ h ok (fun x hx => r x (List.mem_append_left _ hx))
        · exact r y (List.mem_append_right _ h')
      · contradiction

theorem glue (p : Piece e u v) (q : Piece e v w) : Piece e u w :=
  fun x => p (q x)

theorem finish {s : State} (p : Piece e [s] []) : Safe e s :=
  p (by intro x h; contradiction) _ List.mem_cons_self

def Side (e : Context) (m : Source) (u : Nat) : Prop :=
  u ≤ e.G ∧ (u = e.G ∨ Safe e (origin e m u))

theorem skip (e : Context) (m : Source) : Side e m e.G := ⟨Nat.le_refl _,Or.inl rfl⟩

theorem checked {m : Source} {fee : Nat}
    (le : fee ≤ e.G) (p : Piece e [origin e m fee] []) : Side e m fee :=
  ⟨le,Or.inr (finish p)⟩

#print axioms part
#print axioms checked
end S8Blue.Walk
