module

public import CoulombBEC.TransferTrail

/-!
# Jump energy of the constrained configuration paths
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}
    {f : Family N A → ℝ}

def jump (u v : A → ℝ) (f : Family N A → ℝ) :=
  edge u v (fun Y p ↦ (f Y - f (change Y p))^2)

theorem jump_rev (u v : A → ℝ) (f : Family N A → ℝ) : jump u v f = jump v u f := by
  rw [jump,edge_rev,jump]
  congr 1
  funext Y p
  rw [swapped,sub_sq_comm]

theorem trail_mono (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    {G H : Trail N A} (h : ∀ Y p q, G Y p q ≤ H Y p q) :
    trail u v G ≤ trail u v H :=
  expect_le_expect fun Y _ ↦ expect_le_expect fun p _ ↦
    mul_le_mul_of_nonneg_left (expect_le_expect fun q _ ↦
      mul_le_mul_of_nonneg_left (h Y p q) (toll_nn hu hv _ q)) (toll_nn hu hv Y p)

theorem trail_linear (u v : A → ℝ) (G H : Trail N A) (a b : ℝ) :
    trail u v (fun Y p q ↦ a*G Y p q + b*H Y p q) =
      a * trail u v G + b * trail u v H := by
  simp only [trail,mul_expect,← expect_add_distrib]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by ring

theorem Cut.jump_first (h : Cut R u v M) (hf : Lives R f) :
    trail u v (fun Y p _ ↦ (f Y - f (change Y p))^2) ≤ M * jump u v f := by
  rw [trail,jump,edge,mul_expect]
  refine expect_le_expect fun Y _ ↦ ?_
  rw [mul_expect]
  refine expect_le_expect fun p _ ↦ ?_
  rw [← expect_mul,mul_left_comm M]
  by_cases hp : toll u v Y p = 0
  · rw [hp,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (toll_nn h.start h.finish ..)
  by_cases hr : R (change Y p)
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change total (toll u v) _ ≤ _
    rw [total_toll]
    exact (mul_le_of_le_one_right (crowd_nn h.finish _) h.source).trans (h.cap₂ _ hr)
  simp [hf _ hr,hf Y (mt (h.stable Y p hp).mpr hr)]

end Turn

end CoulombBEC
