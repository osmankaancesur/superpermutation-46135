import NumericDFS
import WordOps

/-! The directory is checked before use. A missing class identifier is
    harmless and is represented by a position outside the board. -/
namespace Replay8
open S8Blue.Words

structure Book where
  words : Array Nat
  lookup : Std.HashMap Nat Nat

def book (ws : List Nat) : Book := ⟨ws.toArray,Std.HashMap.ofList ws.zipIdx⟩
def index (d : Book) (w : Nat) := (d.lookup[w]?).getD 0
def names (d : Book) (w : Nat) := d.words[index d w]? == some w

def pivot (w : Nat) := ((List.range 8).find? fun i => w >>> (i*4) % 16 == 1).getD 0 % 8
def canonical (w : Nat) := rotate w (pivot w)

def number (c : Book) (w : Nat) :=
  let key := canonical w
  if names c key then index c key else 5040

def blockAt (c : Book) (w width i : Nat) :=
  if i < width then number c (turn w i) else 5040

def tag (w width : Nat) := 8*w + width

def make (d c : Book) (w width : Nat) : Cell :=
  let f := blockAt c w width
  ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,7-width,index d (turn w (width-1)),tag w width⟩

def assemble (d c : Book) (j : Nat) : Cell :=
  let w := (d.words[j/35]?).getD 0
  make d c (forward w (j%35/7)) (7-j%7)

structure Board where
  d : Book
  c : Book
  table : Bank
  full : List Cell

def board (ws : List Nat) : Board :=
  let d := book ws
  let c := book (ws.filter fun w => w%16 == 1)
  let cells := (Array.range (35*d.words.size)).map (assemble d c)
  ⟨d,c,cells,ws.map (fun w => make d c w 7)⟩

def allNamed (ws : List Nat) : Bool :=
  let d := book ws
  ws.all (names d)

/-- Read back a list of exact row tags, in the original direction. -/
def unpackRows : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,t =>
    unpackRows n (Cut40.dropRow t) ++ [tag (t / 16 % wbase) (Cut40.width t)]

def shade (b : Board) (ts : List Nat) (s : ByteArray) :=
  ts.foldl (fun a x => write a (make b.d b.c (x/8) (x%8)) 1) s

def tails (qs : List Nat) (u : Allowed) := qs.foldl nextAllowed u

def job (b : Board) (m : Menu) (u : Allowed) (q : Nat) : Bool :=
  let p := Cut40.history q
  let ys := unpackRows 40 p
  let i := index b.d (turn (p/16%wbase) (Cut40.width p-1))
  pass (dfs b.table m 5 11 71 729 i (7-Cut40.width p) (tails ys u)
    (Cut40.score q) (Cut40.low q) (shade b ys emptyBoard))

def freeMenu (a b : Nat) : Menu :=
  #[(List.range 7).flatMap fun h =>
      (List.range 5).map fun k => (⟨7*k+h,0,1+b*h-a⟩ : Arc)]

def gaps (z : Board) (a b G : Nat) (occupied children : Allowed) : Bool :=
  Nat.ble a G && pass (seeds z.table (freeMenu a b) a b G children z.full
    (shade z occupied.flatten emptyBoard))

#print axioms board
#print axioms job
#print axioms gaps
end Replay8
