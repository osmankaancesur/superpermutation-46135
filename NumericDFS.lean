import Std

/-! Functional checker. Lean can reuse an unshared byte array during
    compiled evaluation. The semantics here are purely persistent. A
    zero-size result is failure, which cannot be undone by write.
    The trail of allowed outputs is shortened one actual row at a time.
    No digest, file handle or external function participates. -/
namespace Replay8

structure Cell where
  i1 : Nat
  i2 : Nat
  i3 : Nat
  i4 : Nat
  i5 : Nat
  i6 : Nat
  i7 : Nat
  loss : Nat
  dest : Nat
  tag : Nat

abbrev Allowed := List (List Nat)

@[inline] def test (s : ByteArray) (i : Nat) : Bool :=
  if h : i < s.size then s[i] != 0 else false
@[inline] def collides (s : ByteArray) (c : Cell) :=
  test s c.i1 || test s c.i2 || test s c.i3 || test s c.i4 || test s c.i5 ||
  test s c.i6 || test s c.i7
@[inline] def fill (s : ByteArray) (i : Nat) (b : UInt8) :=
  if h : i < s.size then s.set i b else s
@[inline] def write (s : ByteArray) (c : Cell) (b : UInt8) :=
  let s := fill s c.i1 b
  let s := fill s c.i2 b
  let s := fill s c.i3 b
  let s := fill s c.i4 b
  let s := fill s c.i5 b
  let s := fill s c.i6 b
  fill s c.i7 b
@[noinline] def follow (u : Allowed) (tag : Nat) : Allowed :=
  u.filterMap fun p => match p with
    | x::xs => if x == tag then some xs else none
    | [] => none
@[inline] def nextAllowed (u : Allowed) (tag : Nat) : Allowed :=
  if u.isEmpty then [] else follow u tag

/-- A slot is 7 times the relative completion number plus the number
    of holes. The menu checker certifies the ordering used by each. -/
structure Arc where
  slot : Nat
  q : Nat
  need : Nat
abbrev Menu := Array (List Arc)
abbrev Bank := Array Cell
@[inline] def choices (t : Menu) (i : Nat) : List Arc :=
  if h : i < t.size then t[i] else []
@[specialize] def each (t : Bank) (base z : Nat) (f : Cell → Nat → ByteArray → ByteArray) :
    List Arc → ByteArray → ByteArray
  | [],s => s
  | e::l,s =>
    if z < e.need then s else
    if h : base+e.slot < t.size then
      let c := t[base+e.slot]
      if collides s c then each t base z f l s else
      let r := f c e.q s
      if r.size == 0 then r else each t base z f l r
    else ByteArray.empty

def dfs (t : Bank) (m : Menu) (a b G : Nat) :
    Nat → Nat → Nat → Allowed → Nat → Nat → ByteArray → ByteArray
  | 0,_,_,_,_,_,s => s
  | n+1,i,q,u,z,low,s =>
    let w := z+a
    each t (35*i) z (fun c q' s =>
      let v := w-b*c.loss
      if v == 0 then s
      else if G < v then
        if v ≤ G+low then
          if (nextAllowed u c.tag).contains [] then s else ByteArray.empty
        else s
      else
        let r := dfs t m a b G n c.dest q' (nextAllowed u c.tag) v (min v low) (write s c 1)
        write r c 0)
      (choices m q) s

/-- At the start of a gap, every positive first row must be full. -/
def seeds (t : Bank) (m : Menu) (a b G : Nat) (u : Allowed) :
    List Cell → ByteArray → ByteArray
  | [],s => s
  | c::l,s =>
    if collides s c then seeds t m a b G u l s
    else
      let r := dfs t m a b G 5039 c.dest 0 (nextAllowed u c.tag) a a (write s c 1)
      if r.size == 0 then r else seeds t m a b G u l (write r c 0)

def emptyBoard := ByteArray.mk (Array.replicate 5040 0)
def pass (s : ByteArray) := s.size != 0

#print axioms dfs
#print axioms seeds
end Replay8
