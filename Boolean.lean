import Proof8Cache
import Refine

/-! A finite input consists of typed rows and trees. No truth value of
    a classical predicate is read by the program below. In particular,
    tree fuel running out is rejection, even at the last child. -/
namespace CoverToChains.Concrete
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal

abbrev Path := List R
abbrev Marks := List Path

def containsPath (paths : Marks) (p : Path) := decide (p ∈ paths)

theorem contains_eq (paths : Marks) : containsPath paths = listed paths := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [containsPath,listed]

def rootsOK (paths : Marks) : Bool :=
  visit rootNext (rowScore NRow.len) 72 (containsPath paths) 769 [] 0 72

theorem roots_sound {paths : Marks} (ok : rootsOK paths = true) : RootRun paths := by
  rw [rootsOK,contains_eq] at ok
  exact visit_mono rootNext_all ok

structure Label where
  a : Int
  b : Int
  G : Int
  -- Each record lists the mark itself, then its left and right charge.
  fees : List (Path × Int × Int)

def charge (d : Label) (m : Path) (back : Bool) : Int :=
  let f := (d.fees.find? fun x => decide (x.1 = m)).map Prod.snd
  let pair := f.getD (0,0)
  if back then pair.1 else pair.2

def amount (d : Label) (m : Path) : Int := val (scoreAt NRow.len d.a d.b) m

def checkArm (d : Label) (M : Marks) (m : Path) (back : Bool) : Bool :=
  let u := charge d m back
  decide (0 ≤ u) && (decide (u = d.G) ||
    cap (armFrom (build M.flatten) m back) (scoreAt NRow.len d.a d.b) d.G none 40320 [] (d.G-u))

def stopOK (d : Label) (M : Marks) : Bool :=
  let C := 7*d.b-d.a
  let X := 65*(11*d.a-5*d.b)
  decide ((M.map (fun m => amount d m + d.G)).sum < X+(C-d.G)) ||
    (decide ((M.map (fun m => amount d m + charge d m true + charge d m false)).sum < X+C)
      && M.all fun m => checkArm d M m true && checkArm d M m false)

def localOK (d : Label) (M kids : Marks) : Bool :=
  let C := 7*d.b-d.a
  let s := scoreAt NRow.len d.a d.b
  decide (M ≠ [] ∧ 0 < d.a ∧ d.a < d.b ∧ 5*d.b ≤ 11*d.a ∧ 0 ≤ d.G ∧ d.G ≤ C) &&
    stopOK d M &&
    visit (extend (build M.flatten)) s (C+1) (containsPath kids) 40320 [] 0 d.a &&
    cap (extend (build M.flatten)) s d.G (some C) 40320 [] 0

abbrev Judgement := Verified NRow.len edge NRow.entries apart pool 40320 65

theorem local_sound {d : Label} {M kids : Marks}
    (ok : localOK d M kids = true)
    (children : ∀ y ∈ kids, Judgement (y :: M)) : Judgement M := by
  simp only [localOK,Bool.and_eq_true,decide_eq_true_eq,contains_eq] at ok
  obtain ⟨⟨⟨⟨ne,a,b,sl,g,c⟩,stop⟩,vi⟩,ca⟩ := ok
  refine Verified.node ne d.a d.b d.G a b sl g c kids
    (visit_mono (extend_all M) vi) (cap_mono (extend_all M) ca) ?_ children
  simp only [stopOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true,amount] at stop
  rcases stop with cheap|⟨sum,tests⟩
  · exact Or.inl (of_decide_eq_true cheap)
  refine Or.inr ⟨fun m => charge d m true, fun m => charge d m false, ?_,of_decide_eq_true sum⟩
  intro m hm back
  have test : checkArm d M m back = true := by
    cases back
    · exact (tests m hm).2
    · exact (tests m hm).1
  simp only [checkArm,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  rw [show (if back then charge d m true else charge d m false) = charge d m back by
    cases back <;> rfl]
  exact ⟨test.1, test.2.imp_right (fun h => cap_mono (armFrom_all M m back) h)⟩

inductive Tree where
  | node (label : Label) (children : List (Path × Tree))

def checkTree : Nat → Marks → Tree → Bool
  | 0, _, _ => false
  | fuel+1, M, .node d children =>
      localOK d M (children.map Prod.fst) &&
        children.all fun entry => checkTree fuel (entry.1 :: M) entry.2

theorem checkTree_sound {fuel : Nat} {M : Marks} {t : Tree}
    (h : checkTree fuel M t = true) : Judgement M := by
  induction fuel generalizing M t with
  | zero => simp [checkTree] at h
  | succ n ih =>
    cases t with
    | node d kids =>
      simp only [checkTree,Bool.and_eq_true,List.all_eq_true] at h
      refine local_sound h.1 ?_
      intro y hy
      obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp hy
      exact ih (h.2 entry mem)

abbrev Forest := List (Path × Tree)

def forestOK (n : Nat) (f : Forest) : Bool :=
  f.all fun entry => checkTree n [entry.1] entry.2

theorem forest_sound {n : Nat} {f : Forest} (ok : forestOK n f = true) :
    TreeRuns (f.map Prod.fst) := by
  intro y hy
  obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp hy
  rw [Hunter.ProofsRecursion.card_Vtx,show Nat.factorial 8 = 40320 by decide]
  exact checkTree_sound (List.all_eq_true.mp ok entry mem)

def verify (n : Nat) (f : Forest) : Bool :=
  rootsOK (f.map Prod.fst) && forestOK n f

theorem verified {n : Nat} {f : Forest} (e : verify n f = true) : FiniteCheck := by
  rw [verify,Bool.and_eq_true] at e
  exact finite_of_runs (roots_sound e.1) (forest_sound e.2)

theorem lower_boolean {n : Nat} {f : Forest} (e : verify n f = true)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) :
    46135 ≤ word.length := lower (verified e) word covers

theorem equality_boolean {n : Nat} {f : Forest} (e : verify n f = true)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word)
    (eq : word.length = 46135) : ∃ c : NConfig 8, c.Valid ∧ Restricted c :=
  equality_case (verified e) word covers eq

#print axioms roots_sound
#print axioms local_sound
#print axioms checkTree_sound
#print axioms forest_sound
#print axioms verified
#print axioms lower_boolean
#print axioms equality_boolean
end CoverToChains.Concrete
