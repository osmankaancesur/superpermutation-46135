import EndScan
/-! One positive traversal checks both exceptional first hits and all
    subthreshold gaps. The same routine with G = C checks roots. -/
namespace CoverToChains.Concrete.Indexed
open SuperpermLowerBounds Hunter IntervalBound IntervalBound.Traversal

/-- A successful run counts positive extensions, excluding the initial rows. -/
def sweep (s : R → Int) (C G : Int) (out : Path → Bool) :
    ℕ → List Cell → Path → ℕ → Int → Int → Option ℕ
  | 0,_,_,_,_,_ => some 0
  | n+1,rows,rev,seen,z,low =>
    tally (fun c =>
      let v := z + s c.row
      let bump := if rev.isEmpty then 0 else 1
      if v ≤ 0 ∨ c.bits &&& seen ≠ 0 then some 0
      else if v < C+1 then
        if v ≤ G then
          (sweep s C G out n (get forward c.dest) (c.row :: rev)
            (seen ||| c.bits) v (min low v)).map (· + bump)
        else none
      else if v-low < C+1 then
        if out (c.row::rev).reverse then some bump else none
      else some bump) rows 0

def ports (start : List Cell) (p : Path) : List Cell :=
  match p.getLast? with
  | none => start
  | some y => get forward (right y)

def LegalNext (next : Path → Path) (M : Marks) : Prop :=
  ∀ p x, x ∈ next p → Free NRow.len edge NRow.entries apart M (p ++ [x])

def Starts (next : Path → Path) (s : R → Int) (start : List Cell) : Prop :=
  ∀ x ∈ next [], 0 < s x → cell false x ∈ start

theorem step_ok {next : Path → Path} {s : R → Int} {start : List Cell} {M : Marks}
    (valid : LegalNext next M) (beg : Starts next s start)
    {p : Path} {z : Int} (atZero : p = [] → z = 0)
    {x : R} (hx : x ∈ next p) (pos : 0 < z + s x) :
    cell false x ∈ ports start p ∧ mask x &&& (occupied M.flatten ||| occupied p) = 0 := by
  have f := valid p x hx
  have m := extend_ok f
  simp only [extend,List.mem_filter,Bool.and_eq_true] at m
  refine ⟨?_,masks_free m.2.1 m.2.2⟩
  have pairing : pair false p.getLast? x = true := by
    have k : Join edge false [] (orient false (p ++ [x])) := by
      simpa [Join,orient] using f.clean.links
    simpa [border] using pair_ok k
  have h := candidates_ok (rowPool_all (f.clean.lengths x (by simp))) pairing
  unfold ports
  cases last : p.getLast? with
  | none =>
    have e : p = [] := List.getLast?_eq_none_iff.mp last
    have b := atZero e
    subst p z
    exact beg x hx (by simpa using pos)
  | some y =>
    rw [last] at h
    exact h

theorem sweep_ok {next : Path → Path} {s : R → Int} {start : List Cell} {M : Marks}
    (valid : LegalNext next M) (beg : Starts next s start)
    {p : Path} {z low C G : Int} {n k : ℕ} {out : Path → Bool}
    (atZero : p = [] → z = 0)
    (run : sweep s C G out n (ports start p) p.reverse
        (occupied M.flatten ||| occupied p) z low = some k) :
    visit next s (C+1) out n p z low = true ∧ cap next s G (some C) n p z = true := by
  induction n generalizing p z low k with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [visit,cap,List.all_eq_true,List.all_eq_true]
    apply (show (∀ x ∈ next p, _ ∧ _) → _ from fun h =>
      ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩)
    intro x hx
    dsimp only
    by_cases h : z+s x ≤ 0
    · simp [h]
    obtain ⟨mem,free⟩ := step_ok valid beg atZero hx (by omega)
    rw [sweep] at run
    obtain ⟨m,ok⟩ := tally_ok run mem
    simp only [cell,free,ne_eq,not_true_eq_false,h,or_self,if_false] at ok
    by_cases lo : z+s x < C+1
    · simp only [lo,if_true] at ok
      change (if z + s x ≤ G then
        (sweep s C G out n (get forward (away false x)) (x :: p.reverse)
          (occupied M.flatten ||| occupied p ||| mask x) (z + s x) (min low (z + s x))).map
            (fun y => y + if p.reverse.isEmpty = true then 0 else 1)
        else none) = some m at ok
      by_cases bound : z + s x ≤ G
      · rw [if_pos bound] at ok
        obtain ⟨j,r,_⟩ := Option.map_eq_some_iff.mp ok
        have step := ih (p := p ++ [x]) (z := z+s x) (low := min low (z+s x))
          (k := j) (by simp) (by
            simpa [ports,List.getLast?_concat,more,← Nat.or_assoc,away] using r)
        have top : ¬ C < z+s x := by omega
        simp [h,lo,Option.any,top,bound,step.1,step.2]
      · rw [if_neg bound] at ok
        contradiction
    · have top : C < z+s x := by omega
      by_cases hit : z+s x-low < C+1
      · simp only [lo,if_false,hit,if_true,List.reverse_cons,List.reverse_reverse] at ok
        split at ok
        · rename_i outOK
          simp [h,lo,hit,Option.any,top,outOK]
        · contradiction
      · simp [h,lo,hit,Option.any,top]

#print axioms sweep_ok
end CoverToChains.Concrete.Indexed
