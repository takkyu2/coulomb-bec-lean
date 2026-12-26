module

public import CoulombBEC.MarkedCauchy
public import CoulombBEC.ReversedCost

/-!
# Sharp dependence of the marked norm estimates on the population cap
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}
    {c d : Tags N A} {a : Twins N A} {f : Family N A → ℝ}

theorem double_norm (h : Clamp R u v M) (hf : Lives R f) (a : Twins N A) :
    square (double u v (marks f a)) ≤
      M^2 * trail u v (fun Y p q ↦ (marks f a (change (change Y p) q) p.1 q.1)^2) := by
  rw [square_eq,trail,sq M,mul_expect]
  refine expect_le_expect fun Y _ ↦ ?_
  rw [double_chain h.disjoint]
  have hy := hf.twins h.stable h.disjoint a Y
  rw [double_chain h.disjoint] at hy
  apply (h.toCut.cauchy Y (fun p ↦ 𝔼 q, toll u v (change Y p) q *
    marks f a (change (change Y p) q) p.1 q.1) hy).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.positive
  rw [mul_expect]
  refine expect_le_expect fun p _ ↦ ?_
  rw [mul_left_comm M]
  apply mul_le_mul_of_nonneg_left _ (toll_nn h.start h.finish Y p)
  exact h.toCut.cauchy (change Y p) (fun q ↦ marks f a (change (change Y p) q) p.1 q.1)
    (hf.marked h.stable (fun Z i ↦ a Z p.1 i) (change Y p))

theorem Bill.single_bound (B : Bill R u v M f c a d) :
    square (single u v (mark f c)) ≤ M*invoice u f d :=
  (single_norm B.clamp.toCut B.supported c).trans
    (mul_le_mul_of_nonneg_left B.single_cost B.clamp.positive)

theorem Bill.double_bound (B : Bill R u v M f c a d) :
    square (double u v (marks f a)) ≤ 2*M^3*invoice u f d :=
  (double_norm B.clamp B.supported a).trans ((mul_le_mul_of_nonneg_left B.double_cost
    (sq_nonneg M)).trans_eq (by ring))

end Turn

end CoulombBEC
