import Blueprint
import Codec
import Fast

/-! From fixed natural-number data to typed root intervals and labels.
    Only the three geometric traversals will be hypotheses. A path with
    n rows and h holes is decoded as a bounded composition of h. This
    avoids assuming a relation between an auxiliary score table and the
    path. Even arbitrary instructions respect the two totals when h ≤ 6n. -/
namespace CoverToChains.Concrete.Blue
open S8Blue SuperpermLowerBounds Hunter IntervalBound IntervalBound.Traversal
open CoverToChains.Concrete.Indexed

def takeHoles (n h code : Nat) := max (h - 6*n) (min (min (code % 8) 6) h)

/-- The default is immaterial for coverage. Such a path, like every
    other one, would still have to cover the corresponding true hit. -/
def vertex (w : List Nat) := (asVertex w).getD (idVtx 8)

def nextVertex (x : R) (code : Nat) :=
  vertex ((completions (leave x).val)[(code / 8) % 8]?.getD [])

def buildMark : Nat → Nat → Nat → Vtx 8 → Path
  | 0,_,_,_ => []
  | n+1,h,code,v =>
    let j := takeHoles n h code
    let x : R := ⟨v,7-j⟩
    x :: buildMark n (h-j) (code/64) (nextVertex x code)

def mark (c : Nat) : Path :=
  buildMark (rowCount c) (lost c) (instructions c) (vertex (Cut40.unpack 8 (first c)))

theorem dimensions {n h : Nat} (fit : h ≤ 6*n) (code : Nat) (v : Vtx 8) :
    let p := buildMark n h code v
    p.length = n ∧ holes NRow.len p = h ∧ ∀ x ∈ p, 1 ≤ x.len ∧ x.len ≤ 7 := by
  dsimp only
  induction n generalizing h code v with
  | zero => simp [buildMark,holes]; omega
  | succ n ih =>
    have le : takeHoles n h code ≤ 6 := by unfold takeHoles; omega
    have le' : takeHoles n h code ≤ h := by unfold takeHoles; omega
    have rest : h - takeHoles n h code ≤ 6*n := by unfold takeHoles; omega
    let x : R := ⟨v,7-takeHoles n h code⟩
    obtain ⟨length,count,range⟩ := ih rest (code/64) (nextVertex x code)
    rw [buildMark]
    refine ⟨congrArg Nat.succ length,?_,?_⟩
    · simp only [holes,List.map_cons,List.sum_cons] at count ⊢
      rw [count]
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · dsimp; omega
      · exact range y m

abbrev Rates := List (Path × Nat × Nat)

/-- Use the least assigned charge in case a proposed mark is repeated.
    Distinctness of labels and correctness of the heap layout are not
    hypotheses of the price proof. -/
def minimum (m : Path) (left : Bool) : Rates → Nat
  | [] => 262144
  | (p,l,r)::rest =>
    if m = p then min (if left then l else r) (minimum m left rest)
    else minimum m left rest

def priced (u : Fees) (M : Marks) (a b g : Nat) : Label :=
  ⟨a,b,g,M.map fun m => (m, (minimum m true (M.zip u) : Int),
    (minimum m false (M.zip u) : Int))⟩

def label (c : Nat) (M : Marks) :=
  priced (fees c M.length) M (scale c) (coef c) (capG c)

theorem min_member {m : Path} {l r : Nat} {t : Rates} (mem : (m,l,r) ∈ t)
    (b : Bool) : minimum m b t ≤ if b then l else r := by
  induction t with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨p,u,v⟩ := x
    rw [minimum]
    rcases List.mem_cons.mp mem with h|h
    · cases h
      simp
    split <;> have := ih h <;> omega

theorem find_map {α β : Type} [DecidableEq α] (f : α → β)
    {m : α} {M : List α} (mem : m ∈ M) :
    ((M.map (fun x => (x,f x))).find? fun p => decide (p.1 = m)) = some (m,f m) := by
  induction M with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : x = m
    · subst x; simp
    rw [List.map_cons,List.find?_cons]
    simp only [e,decide_false]
    exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))

theorem charge_eq {M : Marks} {m : Path} (u : Fees) (a b g : Nat)
    (mem : m ∈ M) (side : Bool) :
    charge (priced u M a b g) m side = (minimum m side (M.zip u) : Int) := by
  unfold charge priced
  dsimp only
  rw [find_map (fun m => ((minimum m true (M.zip u) : Int),
      (minimum m false (M.zip u) : Int))) mem]
  cases side <;> rfl

theorem charge_le {M : Marks} {u : Fees} {D : Label}
    (len : u.length = M.length)
    (upper : ∀ e ∈ M.zip u,
      charge D e.1 true + charge D e.1 false ≤ (e.2.1 : Int) + e.2.2) :
    (M.map (fun m => charge D m true + charge D m false)).sum ≤ (total u : Int) := by
  induction M generalizing u with
  | nil => simp
  | cons x xs ih =>
    cases u with
    | nil => simp at len
    | cons t ts =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.zip_cons_cons] at upper
      have e := upper _ List.mem_cons_self
      have rest := ih len (fun p hp => upper p (List.mem_cons_of_mem _ hp))
      simp only [total,List.map_cons,List.sum_cons] at rest e ⊢
      omega

theorem bound_charges (M : Marks) (c : Nat) :
    (M.map (fun m => charge (label c M) m true + charge (label c M) m false)).sum ≤
    (total (fees c M.length) : Int) := by
  apply charge_le (by simp [fees])
  rintro ⟨m,l,r⟩ h
  have mem : m ∈ M := List.of_mem_zip h |>.1
  have e := min_member h true
  have f := min_member h false
  dsimp only [label]
  rw [charge_eq _ _ _ _ mem,charge_eq _ _ _ _ mem]
  simp only [if_true,Bool.false_eq_true,if_false] at e f
  omega


theorem strict {c : Nat} {M : Marks}
    (hyp : good c M.length M.flatten.length (holes NRow.len M.flatten) = true) :
    feesOK (label c M) M = true := by
  have u := bound_charges M c
  have q := total_score NRow.len (scale c) (coef c) 0 M
  unfold net at q
  simp only [Int.sub_zero,Int.zero_mul] at q
  have e : (M.map (fun m => amount (label c M) m)).sum =
      (scale c : Int) * M.flatten.length - (coef c : Int) * holes NRow.len M.flatten := q
  have sum :
      (M.map (fun m => amount (label c M) m + charge (label c M) m true +
        charge (label c M) m false)).sum =
      (M.map (fun m => amount (label c M) m)).sum +
      (M.map (fun m => charge (label c M) m true + charge (label c M) m false)).sum := by
    rw [← List.sum_map_add]
    simp only [Int.add_assoc]
  simp only [good,Bool.and_eq_true,Nat.ble_eq] at hyp
  simp only [feesOK,Bool.and_eq_true,decide_eq_true_eq]
  rw [sum,e,← Int.natCast_mul,← Int.natCast_mul]
  change (0 < (scale c : Int) ∧ (scale c : Int) < coef c ∧
    5*(coef c : Int) ≤ 11*scale c ∧ 0 ≤ (capG c : Int) ∧
    (capG c : Int) ≤ 7*coef c-scale c) ∧
    _ < 65*(11*(scale c : Int)-5*coef c) + (7*coef c-scale c)
  omega

def path : Spec → Path
  | .node c _ => mark c

def geometry (ends : Bool) : Nat → Marks → Spec → Bool
  | 0,_,_ => false
  | n+1,M,.node c kids =>
    let L := mark c :: M
    let d := label c L
    (if ends then (endCount d L).isSome else (gapSweep d L (kids.map path)).isSome) &&
      kids.all (geometry ends n L)

theorem totals {k r h c : Nat} (ok : good c k r h = true) :
    (mark c).length = rowCount c ∧ holes NRow.len (mark c) = lost c := by
  simp only [good,Bool.and_eq_true,Nat.ble_eq] at ok
  have fit : lost c ≤ 6 * rowCount c := by omega
  have e := dimensions fit (instructions c) (vertex (Cut40.unpack 8 (first c)))
  exact ⟨e.1,e.2.1⟩

theorem accepted {n : Nat} {t : Spec} {M : Marks}
    (a : S8Blue.audit n M.length M.flatten.length (holes NRow.len M.flatten) t = true)
    (e : geometry true n M t = true) (g : geometry false n M t = true) :
    Judgement (path t :: M) := by
  induction n generalizing M t with
  | zero => simp [S8Blue.audit] at a
  | succ n ih =>
    cases t with
    | node c kids =>
      simp only [S8Blue.audit,Bool.and_eq_true,List.all_eq_true] at a
      simp only [geometry,if_true,Bool.false_eq_true,if_false,
        Bool.and_eq_true,List.all_eq_true,Option.isSome_iff_exists] at e g
      obtain ⟨i,hi⟩ := e.1
      obtain ⟨j,hj⟩ := g.1
      have cnt := totals a.1
      have r : (mark c :: M).flatten.length = M.flatten.length + rowCount c := by
        simp [cnt.1,Nat.add_comm]
      have h : holes NRow.len (mark c :: M).flatten = holes NRow.len M.flatten + lost c := by
        have eq := cnt.2
        simp only [List.flatten_cons,holes,List.map_append,List.sum_append] at eq ⊢
        omega
      rw [path]
      refine node_ok (by simp) (strict ?_) hi hj ?_
      · rw [r,h]; exact a.1
      intro y mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      exact ih (by rw [r,h]; exact a.2 x hx) (e.2 x hx) (g.2 x hx)

theorem all_ok {ts : List Spec} (ar : inspect ts = true)
    (e : ts.all (geometry true 3 []) = true) (g : ts.all (geometry false 3 []) = true) :
    TreeRuns (ts.map path) := by
  intro p hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  rw [Hunter.ProofsRecursion.card_Vtx,show Nat.factorial 8 = 40320 by decide]
  exact accepted (M := []) (List.all_eq_true.mp ar t ht)
    (List.all_eq_true.mp e t ht) (List.all_eq_true.mp g t ht)

#print axioms dimensions
#print axioms bound_charges
#print axioms strict
#print axioms accepted
#print axioms all_ok
end CoverToChains.Concrete.Blue
