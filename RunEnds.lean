import EndScan

/-! Command-line replay. Each line reports one root, its complete subtree,
    and the number of positive endpoint continuations. No gap traversal. -/
open CoverToChains.Concrete CoverToChains.Concrete.Indexed

def ends : ℕ → Marks → Tree → Option (ℕ × ℕ)
  | 0,_,_ => none
  | n+1,M,.node d kids => do
    guard (0 < d.a ∧ d.a < d.b ∧ 5*d.b ≤ 11*d.a ∧ 0 ≤ d.G ∧ d.G ≤ 7*d.b-d.a)
    guard ((M.map (fun m => amount d m + charge d m true + charge d m false)).sum <
       65*(11*d.a-5*d.b) + (7*d.b-d.a))
    let steps ← endCount d M
    kids.foldlM (fun pair e => do
      let (nodes,more) ← ends n (e.1::M) e.2
      return (pair.1+nodes,pair.2+more)) (1,steps)

def main : IO Unit := do
  let input ← IO.getStdin
  let mut root := 0
  let mut nodes := 0
  let mut steps := 0
  IO.eprintln s!"cycles {inverse.size} forward {forward.size} backward {backward.size}"
  unless inverse.size == 5040 && forward.size == 6720 && backward.size == 6720 do
    throw (IO.userError "unexpected index size")
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (x,t) := readLine line.trimAscii.toString
      | throw (IO.userError s!"parse error at {root+1}")
    let some (count,ext) := ends 3 [x] t
      | throw (IO.userError s!"failed endpoint test at {root+1}")
    root := root+1
    nodes := nodes+count
    steps := steps+ext
    IO.println s!"{root}\t{count}\t{ext}"
    if root%400 == 0 then IO.eprintln s!"roots {root} nodes {nodes} steps {steps}"
  if root == 0 then throw (IO.userError "empty file")
  IO.eprintln s!"total roots {root} nodes {nodes} steps {steps}"
