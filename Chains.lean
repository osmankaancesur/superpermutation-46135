import Accounting

/-!
The accounting from weighted components to a disjoint family of chains.
The row type is abstract. Its interpretation for superpermutations and the
bound on the two ends of a free attachment are separate geometric questions.
-/

namespace IntervalBound

variable {α : Type} (width : α → Nat) (w : α → α → Nat)

def seams : List α → List Nat
  | [] => []
  | [_] => []
  | x :: y :: t => w x y :: seams (y :: t)

def excess (L : List α) : Nat := ((seams w L).map (fun z => z - 3)).sum

def blocks (L : List α) : Nat := (L.map width).sum

def holes (L : List α) : Nat := (L.map fun x => 7 - width x).sum

def useCount (F : List (List α)) : Nat := F.flatten.length + F.length

def Simple (F : List (List α)) : Prop :=
  ∀ A ∈ F, A ≠ [] ∧ ∀ t ∈ seams w A, t = 3

structure Cut (L : List α) (budget : Nat) (F : List (List α)) : Prop where
  sub : F.flatten.Sublist L
  links : Simple w F
  le : useCount F ≤ budget
  value : blocks width L + 6 * useCount F ≤ blocks width F.flatten + 6 * budget

theorem blocks_add (A B : List α) :
    blocks width (A ++ B) = blocks width A + blocks width B := by
  simp [blocks]

theorem combine {L M : List α} {b c : Nat} {F G : List (List α)}
    (h : Cut width w L b F) (k : Cut width w M c G) :
    Cut width w (L ++ M) (b+c) (F ++ G) := by
  have u : useCount (F ++ G) = useCount F + useCount G := by
    simp only [useCount,List.flatten_append,List.length_append]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.flatten_append]
    exact h.sub.append k.sub
  · intro A ha
    rcases List.mem_append.mp ha with ha|ha
    · exact h.links A ha
    · exact k.links A ha
  · rw [u]
    exact Nat.add_le_add h.le k.le
  · rw [u, List.flatten_append, blocks_add, blocks_add]
    have := h.value
    have := k.value
    omega

theorem partition (L : List α) (lower : ∀ x ∈ seams w L, 3 ≤ x) :
    ∃ F, F.flatten = L ∧ Simple w F ∧ F.length ≤ excess w L + 1 := by
  induction L with
  | nil => exact ⟨[],rfl,by simp [Simple],by simp⟩
  | cons x rest ih =>
    cases rest with
    | nil => exact ⟨[[x]],by simp,by simp [Simple,seams],by simp⟩
    | cons y ys =>
      have lo : ∀ t ∈ seams w (y :: ys), 3 ≤ t := by
        intro t ht
        exact lower t (by rw [seams]; exact List.mem_cons_of_mem _ ht)
      obtain ⟨F,flat,good,cost⟩ := ih lo
      have delta : excess w (x :: y :: ys) = w x y - 3 + excess w (y :: ys) := by
        simp only [excess,seams,List.map_cons,List.sum_cons]
      by_cases eq : w x y = 3
      · cases F with
        | nil => simp at flat
        | cons A S =>
          cases A with
          | nil => exact (good [] (by simp)).1 rfl |>.elim
          | cons a T =>
            simp only [List.flatten_cons,List.cons_append,List.cons.injEq] at flat
            obtain ⟨rfl,flat⟩ := flat
            refine ⟨(x :: a :: T) :: S, by simp [flat],?_,?_⟩
            · intro B hb
              rcases List.mem_cons.mp hb with rfl|hb
              · refine ⟨by simp,?_⟩
                intro z hz
                rw [seams] at hz
                rcases List.mem_cons.mp hz with rfl|hz
                · exact eq
                · exact (good (a :: T) (by simp)).2 _ hz
              · exact good B (List.mem_cons_of_mem _ hb)
            · simp only [List.length_cons] at cost ⊢
              omega
      · have e : 3 ≤ w x y := lower _ (by rw [seams];simp)
        refine ⟨[x] :: F,by simp [flat],?_,?_⟩
        · intro A hA
          rcases List.mem_cons.mp hA with rfl|hA
          · simp [seams]
          · exact good A hA
        · simp only [List.length_cons]
          omega

theorem paid (L : List α) (lower : ∀ x ∈ seams w L, 3 ≤ x)
    (b : Nat) (room : L.length + excess w L + 1 ≤ b) :
    ∃ F, Cut width w L b F := by
  obtain ⟨F,h,g,p⟩ := partition w L lower
  have le : useCount F ≤ b := by unfold useCount;rw [h];omega
  exact ⟨F,⟨by rw [h];exact List.Sublist.refl _,g,le,by rw [h];omega⟩⟩

theorem seams_tail (a : α) (t : List α) :
    (seams w t).Sublist (seams w (a :: t)) := by
  cases t with
  | nil => simp [seams]
  | cons x s =>
    rw [seams]
    exact (List.Sublist.refl _).cons _

theorem seams_end (b : α) (t : List α) :
    (seams w t).Sublist (seams w (t ++ [b])) := by
  induction t with
  | nil => simp [seams]
  | cons x t ih =>
    cases t with
    | nil => simp [seams]
    | cons y ys =>
      simp only [List.cons_append,seams]
      exact ih.cons_cons _

theorem excess_sub {a b : List Nat} (h : a.Sublist b) :
    (a.map (fun z => z-3)).sum ≤ (b.map (fun z => z-3)).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons];omega
  | cons_cons _ _ ih => simp only [List.map_cons,List.sum_cons];omega

theorem free_pair (x y : α) (t : List α) (ends : width x + width y ≤ 6)
    (lower : ∀ m ∈ seams w (x :: (t ++ [y])), 3 ≤ m)
    (b : Nat) (room : (x :: (t ++ [y])).length + excess w (x :: (t ++ [y])) ≤ b) :
    ∃ F, Cut width w (x :: (t ++ [y])) b F := by
  have su := (seams_end w y t).trans (seams_tail w x (t ++ [y]))
  have ht : ∀ m ∈ seams w t, 3 ≤ m := fun m hm => lower m (su.subset hm)
  have exp : excess w t ≤ excess w (x :: (t ++ [y])) := excess_sub su
  obtain ⟨F,h,g,p⟩ := partition w t ht
  have le : useCount F + 1 ≤ b := by
    simp only [List.length_cons,List.length_append,List.length_nil] at room
    unfold useCount
    rw [h]
    omega
  refine ⟨F,⟨?_,g,by omega,?_⟩⟩
  · rw [h]
    exact (List.sublist_append_left t [y]).cons x
  · rw [h]
    have m : blocks width (x :: (t ++ [y])) = width x + (blocks width t + width y) := by
      simp [blocks]
    omega

theorem free_one (x : α) (endpt : width x ≤ 6) (b : Nat) (room : 1 ≤ b) :
    ∃ F, Cut width w [x] b F := by
  refine ⟨[],⟨by simp,by simp [Simple],by simp [useCount],?_⟩⟩
  simp [blocks,useCount]
  omega



theorem mass (L : List α) (b : ∀ x ∈ L, width x ≤ 7) :
    blocks width L + holes width L = 7 * L.length := by
  induction L with
  | nil => simp [blocks,holes]
  | cons a t ih =>
    have m := b a (by simp)
    have h := ih (fun x hx => b x (by simp [hx]))
    simp only [blocks,holes,List.map_cons,List.sum_cons,List.length_cons] at h ⊢
    omega

def rowScore (x : α) : Int := 5 - 11 * ((7-width x : Nat) : Int)

theorem scoreList (L : List α) :
    (L.map (rowScore width)).sum = 5 * (L.length : Int) - 11 * (holes width L : Int) := by
  induction L with
  | nil => simp [holes]
  | cons a t ih =>
    simp only [holes,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
       Int.natCast_one,rowScore] at ih ⊢
    omega

theorem allScores (F : List (List α)) :
    ((F.map (List.map (rowScore width))).map List.sum).sum =
      5 * (F.flatten.length : Int) - 11 * (holes width F.flatten : Int) := by
  suffices ((F.map (List.map (rowScore width))).map List.sum).sum =
      (F.flatten.map (rowScore width)).sum from this.trans (scoreList width F.flatten)
  induction F with
  | nil => simp
  | cons a t ih => simp only [List.flatten_cons,List.map_append,List.sum_append,List.map_cons,
        List.sum_cons,ih]

structure Admissible (F : List (List α)) : Prop where
  good : Simple w F
  lengths : ∀ x ∈ F.flatten, 1 ≤ width x ∧ width x ≤ 7
  value : 420 + holes width F.flatten + 6 * F.length ≤ F.flatten.length
  space : holes width F.flatten + 7 * F.length ≤ 350
  spare : holes width F.flatten ≤ 343

theorem sufficient_cut {L : List α} {b : Nat} {F : List (List α)}
    (hc : Cut width w L b F) (bound : b ≤ 770)
    (size : 5040 ≤ blocks width L) (len : ∀ x ∈ L, 1 ≤ width x ∧ width x ≤ 7) :
    Admissible width w F := by
  have ll : ∀ x ∈ F.flatten, 1 ≤ width x ∧ width x ≤ 7 :=
    fun x hx => len x (hc.sub.subset hx)
  have eq := mass width F.flatten (fun x hx => (ll x hx).2)
  have val := hc.value
  have le := hc.le
  unfold useCount at val le
  have good : 420 + holes width F.flatten + 6 * F.length ≤ F.flatten.length := by omega
  have nonempty : 0 < F.length := by
    apply Classical.byContradiction
    intro h
    have emp := List.eq_nil_of_length_eq_zero (show F.length = 0 by omega)
    simp [emp] at good
  exact ⟨hc.links,ll,good,by omega,by omega⟩

theorem selected {F : List (List α)} (hf : Admissible width w F) :
    ∃ x ∈ F, ∃ a y b, x = a ++ y ++ b ∧ FirstHit 72 (y.map (rowScore width)) := by
  let Q := F.map (List.map (rowScore width))
  have n : Q.length = F.length := by simp [Q]
  have h₁ := hf.value
  have h₂ := hf.space
  have ne : Q ≠ [] := by
    intro h
    have eq := List.eq_nil_of_length_eq_zero (show F.length = 0 by simp [← n,h])
    simp [eq] at h₁
  obtain ⟨x,hx,a,y,b,e,good⟩ :=
    critical Q ne F.flatten.length (holes width F.flatten) (allScores width F) (by omega) (by omega)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,v,h,k,rfl⟩ := List.map_eq_append_iff.mp e
  obtain ⟨u₁,u₂,e',rfl,rfl⟩ := List.map_eq_append_iff.mp k
  exact ⟨z,hz,u₁,u₂,v,by rw [h,e'],good⟩

#print axioms sufficient_cut
#print axioms selected



/-- Sum the inequalities for the list of hanging components. -/
theorem components {β : Type} (rows : β → List α) (price : β → Nat)
    (H : List β) (c : ∀ z ∈ H, ∃ F, Cut width w (rows z) (price z) F) :
    ∃ F, Cut width w (H.flatMap rows) (H.map price).sum F := by
  induction H with
  | nil => exact ⟨[],⟨by simp, by simp [Simple],by simp [useCount],by simp [blocks,useCount]⟩⟩
  | cons x t ih =>
    obtain ⟨F,h⟩ := c x (by simp)
    obtain ⟨G,g⟩ := ih (fun z hz => c z (by simp [hz]))
    exact ⟨F ++ G, by simpa using combine width w h g⟩

/-- A zero attachment price entails a bound on the width of the two ends. -/
def EndBound (L : List α) : Prop :=
  (∀ x, L = [x] → width x ≤ 6) ∧
  ∀ x y t, L = x :: (t ++ [y]) → width x + width y ≤ 6

theorem attachment (L : List α) (extra : Nat)
    (lo : ∀ z ∈ seams w L, 3 ≤ z) (geom : extra = 0 → EndBound width L) :
    ∃ F, Cut width w L (L.length + excess w L + extra) F := by
  by_cases h : extra = 0
  · have g := geom h
    cases L with
    | nil => exact ⟨[],⟨by simp,by simp [Simple],by simp [useCount],by simp [blocks,useCount]⟩⟩
    | cons x rest =>
      by_cases e : rest = []
      · subst rest
        exact free_one width w x (g.1 _ rfl) _ (by simp; omega)
      have split : ∃ t y, rest = t ++ [y] := by
        have xr := List.reverse_reverse rest
        cases hrev : rest.reverse with
        | nil => rw [hrev] at xr; exact (e xr.symm).elim
        | cons y t =>
          rw [hrev,List.reverse_cons] at xr
          exact ⟨t.reverse,y,xr.symm⟩
      obtain ⟨t,y,rfl⟩ := split
      exact free_pair width w x y t (g.2 _ _ _ rfl) lo _ (by omega)
  · exact paid width w L lo _ (by omega)

/-- Form a sublist of all rows and produce all the numerical hypotheses for
the two searches, including existence of one critical interval. -/
theorem extract {β : Type} (rows : β → List α) (extra : β → Nat)
    (K : List α) (H : List β)
    (klo : ∀ z ∈ seams w K, 3 ≤ z)
    (hlo : ∀ a ∈ H, ∀ z ∈ seams w (rows a), 3 ≤ z)
    (geom : ∀ a ∈ H, extra a = 0 → EndBound width (rows a))
    (lens : ∀ x ∈ K ++ H.flatMap rows, 1 ≤ width x ∧ width x ≤ 7)
    (size : 5040 ≤ blocks width (K ++ H.flatMap rows))
    (cost : K.length + excess w K +
        (H.map fun a => (rows a).length + excess w (rows a) + extra a).sum ≤ 769) :
    ∃ F, F.flatten.Sublist (K ++ H.flatMap rows) ∧ Admissible width w F ∧
      ∃ x ∈ F, ∃ a y b, x = a ++ y ++ b ∧ FirstHit 72 (y.map (rowScore width)) := by
  obtain ⟨F,h⟩ := paid width w K klo (K.length + excess w K + 1) (by omega)
  obtain ⟨G,g⟩ := components width w rows
    (fun a => (rows a).length + excess w (rows a) + extra a) H
    (fun a ha => attachment width w (rows a) (extra a) (hlo a ha) (geom a ha))
  have V := combine width w h g
  have ok := sufficient_cut width w V (by omega) size lens
  exact ⟨F ++ G,V.sub,ok,selected width w ok⟩

#print axioms extract


theorem preserve_entries {γ : Type} (f : α → List γ) {U V : List α}
    (s : U.Sublist V) : (U.flatMap f).Sublist (V.flatMap f) := by
  induction s with
  | slnil => exact List.Sublist.refl _
  | cons _ _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons _ _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (List.Sublist.refl _).append ih

theorem preserve_pairwise {γ : Type} (f : α → List γ) {R : γ → γ → Prop} {U V : List α}
    (s : U.Sublist V) (h : (V.flatMap f).Pairwise R) :
    (U.flatMap f).Pairwise R :=
  h.sublist (preserve_entries f s)

#print axioms preserve_pairwise
end IntervalBound

