import WordFacts

/-! Validate the constant-time forward and backward transitions.
    The backward index encodes the inverse order of the final three
    letters and need not equal the forward index. -/
namespace CoverToChains.Concrete.W
open S8Blue S8Blue.Words SuperpermLowerBounds Hunter PreimageChain IntervalBound
open Cut40 (digits unpack)

theorem split_word (x : Vtx 8) :
    ∃ a b c l, x.val = a::b::c::l ∧ a < 16 ∧ b < 16 ∧ c < 16 ∧
      l.length = 5 ∧ (∀ j ∈ l, j < 16) := by
  have small := Cut.bounds x
  have len := x.property.length
  generalize x.val = u at *
  match u with
  | [] | [_] | [_,_] => simp at len
  | a::b::c::l =>
    refine ⟨a,b,c,l,rfl,small _ (by simp),small _ (by simp),small _ (by simp),?_,
       fun j hj => small _ (by simp [hj])⟩
    simp at len; omega

theorem shuffle_eq {a b c : Nat} (ha : a < 16) (hb : b < 16) (hc : c < 16) (l : List ℕ)
    (k : Nat) :
    shuffle (digits (a::b::c::l)) k =
    match k with
    | 0 => digits [a,c,b]
    | 1 => digits [b,a,c]
    | 2 => digits [b,c,a]
    | 3 => digits [c,a,b]
    | _ => digits [c,b,a] := by
  have u : digits (a::b::c::l) % 16 = a := by simp only [digits]; omega
  have v : digits (a::b::c::l) / 16 % 16 = b := by simp only [digits]; omega
  have w : digits (a::b::c::l) / 256 % 16 = c := by simp only [digits]; omega
  unfold shuffle
  simp only [u,v,w]
  split <;> simp [digits]

theorem forward_at (v : Vtx 8) {k : Nat} (hk : k < 5) :
    ∃ l, (completions (sigmaInv v).val)[k]? = some l ∧
      forward (vertexCode v) k = digits l := by
  obtain ⟨a,b,c,w,e,ha,hb,hc,len,_⟩ := split_word (sigmaInv v)
  have t : rotate (vertexCode v) 7 = digits (a::b::c::w) := by
    rw [rotate_ok _ (by decide)]
    exact congrArg digits e
  have d : digits (a::b::c::w)/4096 = digits w := by simp only [digits]; omega
  simp only [forward,t,d,shuffle_eq ha hb hc,e,completions]
  interval_cases k <;> simp [digits_append,len]

theorem forward_mem {x y : R} (h : edge x y = 3) (dis : apart x.lastEntry y.entry) :
    ∃ k < 5, forward (vertexCode x.lastEntry) k = vertexCode y.entry := by
  have mem := five_complete h dis
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  have lt := List.getElem?_eq_some_iff.mp hi
  have lim : i < 5 := by rw [← (five_nodup x.exit).1]; exact lt.1
  obtain ⟨l,p,t⟩ := forward_at x.lastEntry lim
  change (completions x.exit.val)[i]? = some l at p
  rw [hi] at p
  exact ⟨i,lim,by rw [t,← Option.some.inj p]⟩

theorem forward_typed (x : R) (s : Nat) (valid : (s/8)%8 ≤ 4) :
    forward (vertexCode x.lastEntry) ((s/8)%8) = vertexCode (Blue.nextVertex x s) := by
  obtain ⟨l,p,t⟩ := forward_at x.lastEntry (Nat.lt_succ_of_le valid)
  have actual := Blue.actual_next x s valid
  rw [leave_eq] at actual
  change (completions x.exit.val)[(s/8)%8]? = some l at p
  rw [actual] at p
  exact t.trans (congrArg digits (Option.some.inj p).symm)

theorem reverse_at {v y : Vtx 8} (mem : y.val ∈ completions v.val) :
    ∃ k < 5, backward (vertexCode y) k = vertexCode (sigma v) := by
  obtain ⟨a,b,c,w,e,ha,hb,hc,len,small⟩ := split_word v
  have finish (k : Nat)
      (p : shuffle (vertexCode y / 1048576) k + 4096 * (vertexCode y % 1048576) =
        digits (a::b::c::w)) :
      backward (vertexCode y) k = vertexCode (sigma v) := by
    simp only [backward,p,← e]
    exact rotate_ok v (by decide)
  rw [e] at mem
  simp only [completions,List.mem_cons,List.not_mem_nil,or_false] at mem
  have fields (t : List Nat) : digits (w++t)%1048576 = digits w ∧
      digits (w++t)/1048576 = digits t := by
    have z := digits_mod t small
    rw [len] at z
    exact z
  rcases mem with e0|e1|e2|e3|e4
  · refine ⟨0,by decide,finish 0 ?_⟩
    rw [vertexCode,e0,(fields _).1,(fields _).2,shuffle_eq ha hc hb]
    simp [digits]; omega
  · refine ⟨1,by decide,finish 1 ?_⟩
    rw [vertexCode,e1,(fields _).1,(fields _).2,shuffle_eq hb ha hc]
    simp [digits]; omega
  · refine ⟨3,by decide,finish 3 ?_⟩
    rw [vertexCode,e2,(fields _).1,(fields _).2,shuffle_eq hb hc ha]
    simp [digits]; omega
  · refine ⟨2,by decide,finish 2 ?_⟩
    rw [vertexCode,e3,(fields _).1,(fields _).2,shuffle_eq hc ha hb]
    simp [digits]; omega
  · refine ⟨4,by decide,finish 4 ?_⟩
    rw [vertexCode,e4,(fields _).1,(fields _).2,shuffle_eq hc hb ha]
    simp [digits]; omega

theorem backward_mem {x y : R} (h : edge x y = 3) (dis : apart x.lastEntry y.entry) :
    ∃ k < 5, backward (vertexCode y.entry) k = vertexCode x.lastEntry := by
  have result := reverse_at (y:=y.entry) (five_complete h dis)
  change ∃ k < 5, backward (vertexCode y.entry) k = vertexCode (sigma (sigmaInv x.lastEntry)) at result
  rwa [Hunter.ProofsStructure.sigma_sigmaInv] at result

#print axioms forward_typed
#print axioms forward_mem
#print axioms backward_mem
end CoverToChains.Concrete.W
