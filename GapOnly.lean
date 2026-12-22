import LightTrees
import NodeShape

/-! A single mathematical coverage condition per gap. No claim about
    running a particular search program occurs in the condition. -/
namespace CoverToChains.Concrete.One
open S8Blue S8Blue.Words S8Blue.Walk SuperpermLowerBounds Hunter PreimageChain
open IntervalBound IntervalBound.Traversal CoverToChains.Concrete.Blue
open CoverToChains.Concrete.W

/-- Every legal inclusion-minimal interval exceeding the local bound
    in the still free orders must be explicitly listed. -/
def Hits (c : Nat) (M kids : Marks) : Prop :=
  ∀ p : Path, Free NRow.len edge NRow.entries apart M p →
    FirstHit ((capG c : Int)+1) (p.map (scoreAt NRow.len (scale c) (coef c))) → p ∈ kids

def Gaps : Nat → Marks → Spec → Prop
  | 0,_,_ => False
  | n+1,M,.node c kids =>
    Hits c (mark c :: M) (kids.map path) ∧ ∀ t ∈ kids, Gaps n (mark c :: M) t

/-- A statement on the actual path labels and the mathematical arm
    choices, including the combined strict arithmetic inequality. -/
def Ends (c : Nat) (M : Marks) : Prop :=
  let a : Int := scale c
  let b : Int := coef c
  let G : Int := capG c
  ∃ left right : Path → Int,
    (∀ m ∈ M, ∀ back : Bool, let u := if back then left m else right m
      0 ≤ u ∧ (u = G ∨ cap (arms NRow.len edge NRow.entries apart pool M m back)
        (scoreAt NRow.len a b) G none 40320 [] (G-u) = true)) ∧
    (M.map (fun x => val (scoreAt NRow.len a b) x + left x + right x)).sum <
      70*(11*a-5*b)+(7*b-a)

def AllEnds : Nat → Marks → Spec → Prop
  | 0,_,_ => False
  | n+1,M,.node c kids =>
    Ends c (mark c :: M) ∧ ∀ t ∈ kids, AllEnds n (mark c :: M) t

theorem one_end {c : Nat} {M : Stack} {u : Fees}
    (v : Valid M) (p : Paid c M M u) (q : Walk.budget c M u = true) :
    Ends c (listOf M) := by
  let D := bill c M u
  refine ⟨fun m => charge D m true, fun m => charge D m false, ?_, strict70 v.count p q⟩
  intro m hm b
  rw [show (if b then charge D m true else charge D m false) = charge D m b by
    cases b <;> rfl]
  exact charges v.read v.proper p hm b

theorem ends {n a b T H : Nat} {M : Stack} {x : Spec} {y : Sheet}
    (v : Valid M) (p : Has n M x y) (q : aligns n x y = true)
    (ok : validate n a b T H x = true) : AllEnds n (listOf M) x := by
  induction n generalizing M x y a b T H with
  | zero => contradiction
  | succ n ih =>
    cases x with
    | node c kids =>
      cases y with
      | node t sheets =>
        simp only [aligns,Bool.and_eq_true] at q
        simp only [validate,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at ok
        obtain ⟨u,paid,budget,rest⟩ := p
        have v' := W.add v ok.1.2 ok.1.1 q.1
        refine ⟨one_end v' paid budget,?_⟩
        intro z hz
        obtain ⟨sheet,p',q'⟩ := matched rest q.2 hz
        exact ih v' p' q' (ok.2 _ hz)

theorem endpoints {ts : List Spec} {ys : List Sheet} (b : scores ts = true)
    (p : Each (Has 3 []) ts ys) (q : aligned ts ys = true) :
    ∀ t ∈ ts, AllEnds 3 [] t := by
  intro t ht
  obtain ⟨y,h,k⟩ := matched p q ht
  have s := Bool.and_eq_true_iff.mp (show tested t = true from List.all_eq_true.mp b t ht)
  exact ends W.empty h k s.2

abbrev InDomain (F : Marks) := Domain NRow.len edge NRow.entries apart F 40320

theorem local_node {F M : Marks} {c k r h : Nat} {kids : List Spec}
    (dom : InDomain F) (ne : M ≠ []) (price : good c k r h = true)
    (sh : plain c kids = true) (hit : Hits c M (kids.map path)) (arm : Ends c M)
    (children : ∀ y ∈ kids.map path, Certified NRow.len F 70 (y::M)) :
    Certified NRow.len F 70 M := by
  let a : Int := scale c
  let b : Int := coef c
  let G : Int := capG c
  let C := 7*b-a
  let s : R → Int := scoreAt NRow.len a b
  simp only [good,Bool.and_eq_true,Nat.ble_eq] at price
  have rates : 0 < a ∧ a < b ∧ 5*b ≤ 11*a ∧ 0 ≤ G ∧ G ≤ C := by
    unfold C G b a
    omega
  obtain ⟨ha,hb,sl,hg,top⟩ := rates
  refine Certified.node ne a b G ha hb sl top (kids.map path) ?_ children
  intro U eq perm
  have onG : ∀ w ∈ U.flatMap Tape.gaps, ∀ l x r, w = l ++ x ++ r →
      FirstHit (G+1) (x.map s) → x ∈ kids.map path := by
    rintro w hw l x r rfl h
    exact hit x (gap_free _ _ _ _ dom eq perm hw).1 h
  have bounds : G = C ∨ Under U s G := by
    rcases S8Blue.simple sh with none|same
    · right
      apply no_breach hg U eq perm
      intro w hw l x r e h
      have mem := onG w hw l x r e h
      simp [none] at mem
    · exact .inl same
  refine ⟨?_,?_,?_⟩
  · intro w hw l x r e h
    rcases bounds with same|safe
    · exact onG w hw l x r e (same.symm ▸ h)
    · have hi := safe w hw l x r e
      have lo : C+1 ≤ val s x := h.1
      omega
  · intro under w hw l x r e _
    rcases bounds with same|safe
    · rw [same]
      exact under w hw l x r e
    · exact safe w hw l x r e
  · intro under
    obtain ⟨L,R',tests,amount⟩ := arm
    exact .inr ⟨L,R',ends_ok _ _ _ _ _ pool_ok dom eq perm _ _ _ _ tests under,amount⟩

theorem tree {F M : Marks} {x : Spec} {n k r h : Nat} (dom : InDomain F)
    (price : S8Blue.audit n k r h x = true) (sh : shape n x = true)
    (gap : Gaps n M x) (arm : AllEnds n M x) :
    Certified NRow.len F 70 (path x::M) := by
  induction n generalizing M x k r h with
  | zero => contradiction
  | succ n ih =>
    cases x with
    | node c kids =>
      simp only [S8Blue.audit,shape,Bool.and_eq_true,List.all_eq_true] at price sh
      obtain ⟨here,gs⟩ := gap
      obtain ⟨ea,es⟩ := arm
      refine local_node dom (by simp) price.1 sh.1 here ea ?_
      intro y hy
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
      exact ih (price.2 _ ht) (sh.2 _ ht) (gs _ ht) (es _ ht)

#print axioms endpoints
#print axioms local_node
#print axioms tree
end CoverToChains.Concrete.One
