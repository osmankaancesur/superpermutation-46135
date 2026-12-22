import Partition
import Chains

/-!
Abstract certificate rule at the row level. Finite-search obligations are
explicit hypotheses, not axioms. The external programs work with concrete
permutation indices. This file does not implement or verify those programs.
-/

namespace IntervalBound
variable {α : Type} (width : α → Nat)

def scoreAt (a b : Int) (x : α) : Int := a - b * ((7 - width x : Nat) : Int)

theorem sum_score (a b : Int) (L : List α) :
    val (scoreAt width a b) L =
        a * (L.length : Int) - b * (holes width L : Int) := by
  induction L with
  | nil => simp [val,holes]
  | cons x t ih =>
    simp only [val,holes,scoreAt,List.map_cons,List.sum_cons,List.length_cons,
        Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one] at ih ⊢
    omega

theorem total_score (a b C : Int) (F : List (List α)) :
    (F.map (net (scoreAt width a b) C)).sum =
      a * (F.flatten.length : Int) - b * (holes width F.flatten : Int) - C * (F.length : Int) := by
  induction F with
  | nil => simp [holes]
  | cons x t ih =>
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_cons,List.length_append,
        Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    rw [show net (scoreAt width a b) C x =
          a * (x.length : Int) - b * (holes width x : Int) - C by
            unfold net; rw [sum_score]]
    simp only [holes,List.map_append,List.sum_append,Int.natCast_add,Int.mul_add] at ih ⊢
    omega

/-- A numerical interface to the tree, used also for families with stronger
estimates on the cost of free attachments. -/
def Priced (F : List (List α)) (quota : Int) : Prop :=
  ∀ a b : Int, 0 < a → a < b → 5*b ≤ 11*a →
    quota * (11*a - 5*b) ≤ (F.map (net (scoreAt width a b) (7*b-a))).sum

theorem priced_of_admissible {w : α → α → Nat} {F : List (List α)}
    (hf : Admissible width w F) {q : Int} (hq : q ≤ 70) : Priced width F q := by
  intro a b ha hb hs
  have val := hf.value
  have sp := hf.space
  have z := price (F.flatten.length : Int) (holes width F.flatten : Int) F.length a b
    (by omega) (by omega) (by omega) (by omega)
  rw [total_score]
  have e := Int.mul_le_mul_of_nonneg_right hq (show 0 ≤ 11*a-5*b by omega)
  grind

/-- Prefix checks on an extension leaving an endpoint of a forced interval. -/
def TestedArm (s : α → Int) (U G : Int) (w : List α) : Prop :=
  (∀ a b, w = a ++ b → a ≠ [] → 0 < G - U + val s a) → G-U+val s w ≤ G

theorem tested_ok {s : α → Int} {U G : Int} {w : List α}
    (tails : ∀ a b, w = a ++ b → val s b ≤ G) (test : TestedArm s U G w) :
    val s w ≤ U := by
  apply arm U G
  · intro a b e
    obtain ⟨p,q,eq,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    exact tails p q eq
  · intro pre
    apply test
    intro a b e h
    exact pre (a.map s) (b.map s) (by rw [e,List.map_append]) (by simp [h])

/-- Concrete arithmetic and the conditions to be supplied by enumerations.
The arms are indexed by their interval. -/
def LocalEvidence (s : α → Int) (C X G : Int) (M kids : List (List α))
    (U : List (Tape α)) : Prop :=
  (∀ w ∈ U.flatMap Tape.gaps, ∀ a x b, w = a ++ x ++ b →
    FirstHit (C+1) (x.map s) → x ∈ kids) ∧
  (Under U s C → ∀ w ∈ U.flatMap Tape.gaps, ∀ a x b, w = a ++ x ++ b →
    Positive (x.map s) → val s x ≤ G) ∧
  (Under U s G →
    (M.map (fun x => val s x + G)).sum < X + (C-G) ∨
    ∃ l r : List α → Int, (∀ t ∈ U, t.Both s l r) ∧
      (M.map (fun m => val s m + l m + r m)).sum < X+C)

/-- One fresh price per node, including at nodes for disjoint exceptions. -/
inductive Certified (F : List (List α)) (quota : Int) : List (List α) → Prop
| node {M : List (List α)} (hne : M ≠ []) (a b G : Int)
    (ha : 0 < a) (hb : a < b) (slope : 5*b ≤ 11*a) (cap : G ≤ 7*b-a)
    (kids : List (List α))
    (test : ∀ U : List (Tape α), U.map Tape.word = F → (U.flatMap Tape.marks).Perm M →
      LocalEvidence (scoreAt width a b) (7*b-a) (quota*(11*a-5*b)) G M kids U)
    (children : ∀ y ∈ kids, Certified F quota (y :: M)) :
    Certified F quota M

theorem certified_excludes {F M : List (List α)} {q : Int}
    (cost : Priced width F q) (c : Certified width F q M) : ¬ Place F M := by
  induction c with
  | node hne a b G ha hb slope cap kids test _ ih =>
    apply certificate_step _ _ _ G (by omega) cap hne (cost a b ha hb slope)
    intro U eq per
    obtain ⟨coverage,small,stop⟩ := test U eq per
    exact ⟨fun w hw l x r e hit => ih x (coverage w hw l x r e hit), small, stop⟩

def AllRoots (F : List (List α)) (q : Int) : Prop :=
  ∀ x ∈ F, ∀ a y b, x = a ++ y ++ b → FirstHit 72 (y.map (rowScore width)) →
    Certified width F q [y]

theorem exclusion_of_certificates {w : α → α → Nat} {F : List (List α)} {q : Int}
    (hf : Admissible width w F) (hq : q ≤ 70) (proof : AllRoots width F q) : False := by
  obtain ⟨x,hx,a,y,b,eq,hit⟩ := selected width w hf
  exact certified_excludes width (priced_of_admissible width hf hq)
    (proof x hx a y b eq hit) (first_place (eq ▸ hx))

end IntervalBound

#print axioms IntervalBound.certified_excludes
#print axioms IntervalBound.exclusion_of_certificates
