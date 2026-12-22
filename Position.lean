import Listed
import Separate

/-! Decode enough of a proposed path to show that equal path values
    have the same position. Ignore both unused bits of a header and
    the entire unused move after the final row. -/
namespace CoverToChains.Concrete.Blue
open S8Blue SuperpermLowerBounds Hunter IntervalBound

theorem actual_next (x : R) (s : Nat) (h : (s/8)%8 ≤ 4) :
    (completions (leave x).val)[(s/8)%8]? = some (nextVertex x s).val := by
  let t := completions (leave x).val
  let i := (s/8)%8
  have hi : i < t.length := by rw [(five_nodup _).1]; exact Nat.lt_succ_of_le h
  have mem := segment (leave x) (List.getElem_mem hi)
  let v : Vtx 8 := ⟨t[i],mem.1⟩
  change t[i]? = some (vertex (t[i]?.getD [])).val
  rw [List.getElem?_eq_getElem hi]
  change some v.val = some ((asVertex v.val).getD _).val
  rw [asVertex_val]; rfl

theorem index_eq (x : R) (s t : Nat) (hs : (s/8)%8 ≤ 4) (ht : (t/8)%8 ≤ 4)
    (eq : nextVertex x s = nextVertex x t) : (s/8)%8 = (t/8)%8 := by
  have facts := five_nodup (leave x)
  have low : (s/8)%8 < (completions (leave x).val).length := by rw [facts.1]; omega
  apply (List.getElem?_inj low facts.2).mp
  rw [actual_next x s hs,actual_next x t ht,eq]

theorem join_digits {p q m : Nat} (lo : p%64 = q%64)
    (high : (p/64)%m = (q/64)%m) : p%(64*m) = q%(64*m) := by
  have a := Nat.mod_add_div (p%(64*m)) 64
  have b := Nat.mod_add_div (q%(64*m)) 64
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),Nat.mod_mul_right_div_self] at a b
  omega

theorem instructions_eq {s t n h g : Nat} (cs : LegalCode s n)
    (ct : LegalCode t n) (hs : count s n = h) (ht : count t n = g)
    (u v : Vtx 8) (eq : buildMark n h s u = buildMark n g t v) :
    s % 2^(6*n-3) = t % 2^(6*n-3) := by
  induction n generalizing s t h g u v with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    obtain ⟨is,ls,rs⟩ := row_at cs hs
    obtain ⟨it,lt,rt⟩ := row_at ct ht
    let x : R := ⟨u,7-takeHoles n h s⟩
    let y : R := ⟨v,7-takeHoles n g t⟩
    change x :: buildMark n (h-takeHoles n h s) (s/64) (nextVertex x s) =
        y :: buildMark n (g-takeHoles n g t) (t/64) (nextVertex y t) at eq
    obtain ⟨row,rest⟩ := List.cons.inj eq
    have w := congrArg NRow.len row
    change 7-takeHoles n h s = 7-takeHoles n g t at w
    have e : s%8 = t%8 := by omega
    cases n with
    | zero => exact e
    | succ n =>
      have high := ih (drop_code cs) (drop_code ct) rs rt _ _ rest
      have next : nextVertex x s = nextVertex y t := by
        rw [buildMark,buildMark] at rest
        exact congrArg NRow.entry (List.cons.inj rest).1
      rw [← row] at next
      have code := index_eq x s t (cs 0 (by omega)).2 (ct 0 (by omega)).2 next
      rw [show 6*(n+1+1)-3 = 6+(6*(n+1)-3) by omega,Nat.pow_add]
      apply join_digits _ high
      omega

theorem slot_eq (d : Nat) {p q : Spec} (hp : tested p = true) (hq : tested q = true)
    (e : path p = path q) : Separate.slot d p = Separate.slot d q := by
  cases p with
  | node c kids =>
    cases q with
    | node z sub =>
      simp only [tested,validate,Bool.and_eq_true,Nat.ble_eq] at hp hq
      have lc := (facts hp.2.1.2 hp.2.1.1).2.1
      have lz := (facts hq.2.1.2 hq.2.1.1).2.1
      have pc := numeric hp.2.1.2
      have pz := numeric hq.2.1.2
      rw [path,path] at e
      rw [e,lz] at lc
      have eq : Separate.key (rowCount c) (instructions c) =
          Separate.key (rowCount z) (instructions z) := by
        unfold mark at e
        rw [lc] at e pz
        unfold Separate.key
        rw [lc,instructions_eq pc.legal pz.legal pc.total pz.total _ _ e]
      simp only [Separate.slot,eq]

theorem no_duplicates {d k : Nat} {ts : List Spec} (p : Separate.run d ts 0 = some k)
    (q : scores ts = true) : (ts.map path).Nodup :=
  Separate.distinct p fun _ a _ b =>
    slot_eq _ (List.all_eq_true.mp q _ a) (List.all_eq_true.mp q _ b)

#print axioms index_eq
#print axioms instructions_eq
#print axioms no_duplicates
end CoverToChains.Concrete.Blue
