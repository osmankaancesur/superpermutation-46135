import LocalScans

namespace IntervalBound.Traversal
variable {α β : Type} (width : α → Nat) (edge : α → α → Nat)
  (entries : α → List β) (apart : β → β → Prop)
  (pool : List α) (fuel : Nat) (quota : Int)

noncomputable def listed (kids : List (List α)) (y : List α) : Bool := by
  classical
  exact decide (y ∈ kids)

/-- Finite tree specification with no quantification over possible families
    or gap locations. The two final alternatives are the coarse bound and
    bounds from both ends of each mark. -/
inductive Verified : List (List α) → Prop
| node {M : List (List α)} (hne : M ≠ []) (a b G : Int)
    (ha : 0 < a) (hb : a < b) (slope : 5*b ≤ 11*a) (hg : 0 ≤ G) (top : G ≤ 7*b-a)
    (kids : List (List α))
    (hits : visit (options width edge entries apart pool M) (scoreAt width a b)
      (7*b-a+1) (listed kids) fuel [] 0 a = true)
    (gaps : cap (options width edge entries apart pool M) (scoreAt width a b)
      G (some (7*b-a)) fuel [] 0 = true)
    (stop : (M.map (fun x => val (scoreAt width a b) x + G)).sum <
        quota*(11*a-5*b) + (7*b-a-G) ∨
      ∃ left right : List α → Int,
        (∀ m ∈ M, ∀ back : Bool, let u := if back then left m else right m
          0 ≤ u ∧ (u = G ∨ cap (arms width edge entries apart pool M m back)
          (scoreAt width a b) G none fuel [] (G-u) = true)) ∧
        (M.map (fun x => val (scoreAt width a b) x + left x + right x)).sum <
          quota*(11*a-5*b) + (7*b-a))
    (children : ∀ y ∈ kids, Verified (y :: M)) : Verified M

theorem tree_sound {F M : List (List α)}
    (full : poolOK width pool) (dom : Domain width edge entries apart F fuel)
    (verified : Verified width edge entries apart pool fuel quota M) :
    Certified width F quota M := by
  classical
  induction verified with
  | @node M hne a b G ha hb slope hg top kids hits gaps stop _ ih =>
    refine Certified.node hne a b G ha hb slope top kids ?_ ih
    intro U eq perm
    constructor
    · intro w hw l x r e hit
      subst w
      obtain ⟨fr,len⟩ := gap_free _ _ _ _ dom eq perm hw
      have route := free_route _ _ _ _ _ full fr
      have mx : ∀ y ∈ x, scoreAt width a b y ≤ a := by
        intro y _
        have := Int.mul_nonneg (show 0 ≤ b by omega)
          (show (0 : Int) ≤ ((7 - width y : Nat) : Int) by omega)
        unfold scoreAt
        omega
      have ok := child_ok _ _ _ (by omega) mx hits route len hit
      unfold listed at ok
      exact of_decide_eq_true ok
    constructor
    · intro under w hw l x r e pos
      subst w
      obtain ⟨fr,len⟩ := gap_free _ _ _ _ dom eq perm hw
      apply gap_ok _ _ hg gaps (free_route _ _ _ _ _ full fr) len _ pos
      intro p q e
      exact under _ hw l p (q ++ r) (by simp [e])
    · intro under
      rcases stop with cheap|⟨left,right,tests,amount⟩
      · exact Or.inl cheap
      exact Or.inr ⟨left,right,ends_ok _ _ _ _ _ full dom eq perm _ _ _ _ tests under,amount⟩

#print axioms tree_sound
end IntervalBound.Traversal
