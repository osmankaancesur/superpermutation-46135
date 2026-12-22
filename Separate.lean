import Blueprint

/-! Disjoint integer positions for the listed paths. Correctness only
    needs equal paths to select equal positions. A bad displacement
    table can cause rejection, never make a duplicate acceptable. -/
namespace S8Blue.Separate

def key (n s : Nat) := n + s % 2^(6*n-3)

def offset (d k : Nat) := (d >>> (9*(k%8179))) % 512
def slot (d : Nat) : Spec → Nat
  | .node c _ =>
    let k := key (rowCount c) (instructions c)
    (k % 32749 + offset d k) % 32749

def run (d : Nat) : List Spec → Nat → Option Nat
  | [], z => some z
  | x::xs, z =>
    let i := slot d x
    if z.testBit i then none else run d xs (z ||| (1 <<< i))

variable {d a b c : Nat} {u v : List Spec}

theorem combine (p : run d u a = some b) (q : run d v b = some c) :
    run d (u ++ v) a = some c := by
  induction u generalizing a with
  | nil =>
    rw [run] at p
    exact Option.some.inj p ▸ q
  | cons x xs ih =>
    rw [run] at p
    rw [List.cons_append,run]
    split at p
    · contradiction
    · rename_i h
      rw [if_neg h]
      exact ih p

theorem fresh (p : run d u a = some b) (y : Spec) (hy : y ∈ u) :
    a.testBit (slot d y) = false := by
  induction u generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    rw [run] at p
    split at p
    · contradiction
    · rename_i h
      rcases List.mem_cons.mp hy with rfl|ht
      · exact Bool.eq_false_iff.mpr h
      have f := ih p ht
      simp only [Nat.testBit_or,Bool.or_eq_false_iff] at f
      exact f.1

theorem distinct {α : Type} {f : Spec → α} (p : run d u a = some b)
    (eq : ∀ x ∈ u, ∀ y ∈ u, f x = f y → slot d x = slot d y) :
    (u.map f).Nodup := by
  induction u generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [run] at p
    split at p
    · contradiction
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih p (fun y hy z hz => eq y (List.mem_cons_of_mem _ hy)
        z (List.mem_cons_of_mem _ hz))⟩
      intro mem
      obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
      have k := eq y (List.mem_cons_of_mem _ hy) x List.mem_cons_self e
      have w := fresh p _ hy
      simp [Nat.testBit_or,Nat.shiftLeft_eq,k] at w

#print axioms combine
#print axioms distinct
end S8Blue.Separate
