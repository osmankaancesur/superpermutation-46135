import CoverToChains
import LowerBounds.SBridgeRelabel
import TreeProof
import Transport

/- Transport the entire family, so that the only root whose certificate
   is requested starts at the identity. Transport its certificate back through the inverse labelling. -/
namespace CoverToChains
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal
noncomputable section

def renameRow (f : Relabelling 8) (x : R) : R := ⟨relabelV f x.entry, x.len⟩

variable (f : Relabelling 8)
theorem move_iter (i : Nat) (v : Vtx 8) :
    relabelV f (tau2V^[i] v) = tau2V^[i] (relabelV f v) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      relabelV_tau2V (by decide),ih]

theorem move_entries (L : List R) :
    rowsEntries (L.map (renameRow f)) = (rowsEntries L).map (relabelV f) := by
  simp only [rowsEntries,List.flatMap_map,List.map_flatMap,NRow.entries,
    renameRow,List.map_map,Function.comp_def,move_iter]

theorem move_edge (x y : R) : edge (renameRow f x) (renameRow f y) = edge x y := by
  have e : (renameRow f x).exit = relabelV f x.exit := by
    simp only [NRow.exit,renameRow,relabelV_sigmaInv,move_iter]
  unfold edge
  rw [e]
  exact ew_relabelV f _ _

theorem move_seams (L : List R) :
    seams edge (L.map (renameRow f)) = seams edge L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.map_cons,List.map_cons,seams,seams,move_edge]
      rw [List.map_cons] at ih
      rw [ih]

theorem move_family {F : List (List R)}
    (d : (rowsEntries F.flatten).Pairwise apart) (a : Legal NRow.len edge F) :
    let K := F.map (List.map (renameRow f))
    (rowsEntries K.flatten).Pairwise apart ∧ Legal NRow.len edge K := by
  dsimp only
  rw [← List.map_flatten,move_entries]
  refine ⟨d.map _ (fun x y h k => h ((relabelV_isRotated_iff f x y).mp k)),?_⟩
  have count : holes NRow.len (F.flatten.map (renameRow f)) = holes NRow.len F.flatten := by
    simp [holes,renameRow,Function.comp_def]
  constructor
  · intro L h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    have g := a.good l hl
    exact ⟨fun e => g.1 (List.map_eq_nil_iff.mp e),by rw [move_seams]; exact g.2⟩
  · rw [← List.map_flatten]
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact a.lengths y hy
  · simpa only [← List.map_flatten,count] using a.spare

def Anchor (x : R) : Prop := x.entry = idVtx 8

/-- Slow mathematical specification. The order of the finite universe
    and the speed of evaluating the predicates play no logical role. -/
def pool : List R :=
  (Finset.univ : Finset (Vtx 8)).toList.flatMap fun e =>
    (List.range 7).map fun i => (⟨e,i+1⟩ : R)

theorem pool_ok : poolOK NRow.len pool := by
  intro x lo hi
  unfold pool
  refine List.mem_flatMap.mpr ⟨x.entry,by simp, List.mem_map.mpr
    ⟨x.len-1,List.mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel lo]

def choices (p : List R) : List R := by
  classical
  exact pool.filter fun x =>
      decide (Clean NRow.len edge NRow.entries apart (p ++ [x]) ∧
        (p = [] → Anchor x ∧ x.len = 7))

theorem choices_cover : Generates NRow.len edge NRow.entries apart Anchor choices := by
  intro p x cl first
  have len := cl.lengths x (by simp)
  unfold choices
  rw [List.mem_filter]
  classical
  exact ⟨pool_ok x len.1 len.2,decide_eq_true ⟨cl,first⟩⟩

def RootRun (roots : List (List R)) : Prop :=
  visit choices (rowScore NRow.len) 72 (listed roots) 769 [] 0 72 = true

def TreeRuns (roots : List (List R)) : Prop :=
  ∀ y ∈ roots, Verified NRow.len edge NRow.entries apart pool (Fintype.card (Vtx 8)) 65 [y]

theorem domain_of {F : List (List R)}
    (d : (rowsEntries F.flatten).Pairwise apart) (a : Legal NRow.len edge F) :
    Domain NRow.len edge NRow.entries apart F (Fintype.card (Vtx 8)) := by
  classical
  refine ⟨d,a,?_,fun {_ _} h k => h k.symm⟩
  have nodup : (rowsEntries F.flatten).Nodup := d.imp (by
    intro x y h e
    subst y
    exact h (List.IsRotated.refl _))
  have le : (rowsEntries F.flatten).length ≤ Fintype.card (Vtx 8) := by
    rw [← List.toFinset_card_of_nodup nodup]
    exact Finset.card_le_univ _
  have rows (L : List R) (hl : ∀ x ∈ L, 1 ≤ x.len) :
      L.length ≤ blocks NRow.len L := by
    induction L with
    | nil => simp [blocks]
    | cons x t ih =>
      have h := hl x (by simp)
      have k := ih (fun y hy => hl y (by simp [hy]))
      simp only [blocks,List.map_cons,List.sum_cons,List.length_cons] at k ⊢
      omega
  have h := rows F.flatten (fun x hx => (a.lengths x hx).1)
  rw [entry_count] at h
  exact Nat.le_trans h le

theorem undo_rename (f : Relabelling 8) :
    ∃ g : R → R, (∀ x, renameRow f (g x) = x) ∧ (∀ x, g (renameRow f x) = x) := by
  classical
  have inj : Function.Injective (relabelV f) := by
    intro x y e
    apply Subtype.ext
    exact List.map_injective_iff.mpr f.inj (congrArg Subtype.val e)
  let equiv := Equiv.ofBijective (relabelV f) (Finite.injective_iff_bijective.mp inj)
  refine ⟨fun x => ⟨equiv.symm x.entry,x.len⟩,?_,?_⟩
  · rintro ⟨v,n⟩
    exact congrArg (fun w => (⟨w,n⟩ : R)) (equiv.apply_symm_apply v)
  · rintro ⟨v,n⟩
    exact congrArg (fun w => (⟨w,n⟩ : R)) (equiv.symm_apply_apply v)

theorem finite_of_runs {roots : List (List R)}
    (scan : RootRun roots) (trees : TreeRuns roots) : FiniteCheck := by
  intro F d good lengths spare L hL l y r e hit
  have a : Legal NRow.len edge F := ⟨good,lengths,spare⟩
  subst L
  have cl := clean_interval _ _ _ _ (clean_member _ _ _ _ d a hL)
  obtain ⟨_,_,_,x,t,rfl,w⟩ := root_data _ (fun z hz => (cl.lengths z hz).2) cl.spare hit
  let g := normRelabelling x.entry
  let K := F.map (List.map (renameRow g))
  let Y := (x :: t).map (renameRow g)
  obtain ⟨dk,ak⟩ := move_family g d a
  have hk : l.map (renameRow g) ++ Y ++ r.map (renameRow g) ∈ K := by
    simpa only [List.map_append] using List.mem_map_of_mem (f := List.map (renameRow g)) hL
  have ck := clean_interval _ _ _ _ (clean_member _ _ _ _ dk ak hk)
  have hy : FirstHit 72 (Y.map (rowScore NRow.len)) := by
    rw [show Y.map (rowScore NRow.len) = (x::t).map (rowScore NRow.len) by
      unfold Y; rw [List.map_map]; rfl]
    exact hit
  have anchor : Anchor (renameRow g x) := relabelV_normRelabelling x.entry
  have route : Route choices [] Y :=
    root_route _ _ _ _ choices_cover anchor w ck
  have yes := covers_root _ _ _ (fun z hz => (ck.lengths z hz).2) ck.spare hy route scan
  classical
  unfold listed at yes
  have mem : Y ∈ roots := of_decide_eq_true yes
  have cert : Certified NRow.len K 65 [Y] :=
    tree_sound _ _ _ _ _ _ _ pool_ok (domain_of dk ak) (trees Y mem)
  obtain ⟨undo,fg,gf⟩ := undo_rename g
  have original := Transport.back (renameRow g) undo fg gf NRow.len (fun _ => rfl) (F := F) cert
  simpa only [List.map_cons,List.map_nil,show Y.map undo = x::t from
    Transport.undo (renameRow g) undo gf (x::t)] using original

theorem lower_normalized {roots : List (List R)}
    (scan : RootRun roots) (trees : TreeRuns roots)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) :
    46135 ≤ word.length :=
  lower (finite_of_runs scan trees) word covers

theorem equality_normalized {roots : List (List R)}
    (scan : RootRun roots) (trees : TreeRuns roots)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word)
    (eq : word.length = 46135) : ∃ c : NConfig 8, c.Valid ∧ Restricted c :=
  equality_case (finite_of_runs scan trees) word covers eq

#print axioms choices_cover
#print axioms move_family
#print axioms finite_of_runs
#print axioms lower_normalized
#print axioms equality_normalized
end
end CoverToChains
