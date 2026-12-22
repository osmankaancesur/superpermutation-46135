import Blueprint

/-! This property is specific to the stored certificate. A node with
    children has G = C. It permits a single minimal-hit search above G. -/
namespace S8Blue
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 64000000

def plain (c : Nat) (kids : List Spec) :=
  kids.isEmpty || Nat.beq (capG c + scale c) (7 * coef c)

def shape : Nat → Spec → Bool
  | 0, _ => false
  | n+1, .node c kids => plain c kids && kids.all (shape n)

theorem simple {c : Nat} {kids : List Spec} (h : plain c kids = true) :
    kids = [] ∨ (capG c : Int) = 7 * (coef c : Int) - scale c := by
  simp only [plain,Bool.or_eq_true,List.isEmpty_iff,Nat.beq_eq] at h
  exact h.imp_right (fun eq => by omega)

#print axioms simple
end S8Blue
