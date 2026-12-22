import Boolean
import Hits

/-!
A private text format for *inputs* to the Boolean verifier. Parser
correctness is not a hypothesis in the theorem. Even if it read an
entirely different forest, that forest would still have to pass verify.
-/
namespace CoverToChains.Concrete
open SuperpermLowerBounds Hunter IntervalBound

def digit (c : Char) : Option ℕ :=
  if c.isDigit then some (c.toNat - '0'.toNat) else none

def readPath : Vtx 8 → List Char → List Char → Option Path
  | v, l :: ls, steps => do
      let n ← digit l
      guard (1 ≤ n ∧ n ≤ 7)
      let x : R := ⟨v,n⟩
      match steps with
      | [] => guard ls.isEmpty; return [x]
      | s :: ss =>
        let t ← digit s
        let e ← (completions (leave x).val)[t]?
        let y ← asVertex e
        return x :: (← readPath y ls ss)
  | _, [], _ => none

def readFees : List ℕ → Option (List (Int × Int))
  | [] => some []
  | l :: r :: t => do return ((l : Int), (r : Int)) :: (← readFees t)
  | _ => none

def readTree : ℕ → Marks → List String → Option ((Path × Tree) × List String)
  | n+1, M, record :: rest => do
      let init :: widths :: codes :: b :: g :: kids :: prices := record.splitOn " " | none
      let digits ← init.toList.mapM digit
      let v ← asVertex (digits.map (·+1))
      let path ← readPath v widths.toList codes.toList
      let q ← b.toNat?
      let G ← g.toNat?
      let k ← kids.toNat?
      let fees ← readFees (← prices.mapM String.toNat?)
      let marks := path :: M
      guard (fees.length = marks.length ∧ k ≤ rest.length)
      let lab : Label := ⟨if q ≤ 220 then 100 else 10000, q, G, marks.zip fees⟩
      let (children,rem) ← (List.range k).foldlM (fun acc _ => do
        let (child,rest') ← readTree n marks acc.2
        return (child :: acc.1,rest')) (([] : Forest),rest)
      return ((path,Tree.node lab children.reverse),rem)
  | _, _, _ => none

def readLine (s : String) : Option (Path × Tree) := do
  let tokens := s.splitOn "\t"
  let (entry,[]) ← readTree tokens.length [] tokens | none
  return entry

def checkLines (n : ℕ) (rows : List String) : Bool :=
  match rows.mapM readLine with
  | some f => verify n f
  | none => false

theorem checkLines_sound {n : ℕ} {rows : List String} (h : checkLines n rows = true) :
    FiniteCheck := by
  unfold checkLines at h
  cases e : rows.mapM readLine <;> rw [e] at h
  case none => contradiction
  case some f => exact verified h

theorem lower_lines {n : ℕ} {rows : List String} (h : checkLines n rows = true)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) :
    46135 ≤ word.length :=
  lower (checkLines_sound h) word covers

#print axioms checkLines_sound
#print axioms lower_lines
end CoverToChains.Concrete
