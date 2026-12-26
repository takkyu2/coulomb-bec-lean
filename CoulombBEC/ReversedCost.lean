module

public import CoulombBEC.TransferBill

/-!
# Mean square costs of reversed single and double corrections
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

namespace Bill

variable [Fintype A] {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}
    {c d : Tags N A} {a : Twins N A} {f : Family N A → ℝ}
    (B : Bill R u v M f c a d)
include B

theorem single_cost :
    edge u v (fun Y p ↦ (mark f c (change Y p) p.1)^2) ≤ invoice u f d := by
  rw [edge_rev]
  simp only [swapped]
  change edge v u (fun Y p ↦ (mark f c Y p.1)^2) ≤ _
  rw [edge_labels B.right u (fun Y i ↦ (mark f c Y i)^2)]
  refine expect_le_expect fun Y _ ↦ ?_
  rw [tab,tab,mul_expect]
  refine expect_le_expect fun i _ ↦ ?_
  rw [mark,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (B.one Y i) (B.clamp.start _))
    (sq_nonneg _)

theorem double_cost :
    trail u v (fun Y p q ↦ (marks f a (change (change Y p) q) p.1 q.1)^2) ≤
      2*M*invoice u f d := by
  rw [trail_rev]
  simp only [swapped]
  change trail v u (fun Y p q ↦ (marks f a Y q.1 p.1)^2) ≤ _
  rw [trail_labels B.right B.clamp.disjoint (fun Y i k ↦ (marks f a Y i k)^2),invoice,mul_expect]
  refine expect_le_expect fun Y _ ↦ ?_
  simp only [marks,mul_pow]
  change table u (fun Z i k ↦ f Z^2*a Z i k^2) Y ≤ _
  have hh : table u (fun Z i k ↦ f Z^2*a Z i k^2) Y =
      f Y^2 * table u (fun Z i k ↦ a Z i k^2) Y := table_pull u (fun Z i k ↦ a Z i k^2) Y _
  rw [hh,mul_left_comm (2*M)]
  by_cases hr : R Y
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (table_cost B.clamp.start B.positive B.two Y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (B.clamp.cap₁ Y hr) zero_le_two)
        (tab_nn B.clamp.start B.positive Y))
  simp [B.supported Y hr]

end Bill

end Turn

end CoulombBEC
