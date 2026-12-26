module

public import CoulombBEC.RegionTail

/-!
# Variance and normalization of the average of two collar weights
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

def blend (u v : A → ℝ) (x : A) := (u x+v x)/2

theorem crowd_blend (u v : A → ℝ) (Y : Family N A) :
    crowd (blend u v) Y = (crowd u Y + crowd v Y)/2 := by
  simp only [crowd,blend,div_eq_mul_inv,← expect_mul,expect_add_distrib]

variable [Fintype A] {u v : A → ℝ} {D : ℝ}

theorem blend_one (hu : (𝔼 x,u x) = 1) (hv : (𝔼 x,v x) = 1) :
    (𝔼 x,blend u v x) = 1 := by
  simp only [blend,div_eq_mul_inv,← expect_mul,expect_add_distrib,hu,hv]
  norm_num

theorem blend_var {f : Family N A → ℝ} (hu : variation u f ≤ D) (hv : variation v f ≤ D) :
    variation (blend u v) f ≤ D := by
  suffices 2*variation (blend u v) f ≤ variation u f + variation v f by linarith
  rw [variation,variation,variation,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun Y _ ↦ ?_
  rw [crowd_blend,mul_pow,mul_pow,mul_pow,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [sq_nonneg (crowd u Y - crowd v Y)]

omit [Fintype A] in
theorem below_roof {U : ℝ} (S : A → Prop) (hp : 0 ≤ U)
    (hu : ∀ x, u x ≤ U) (hs : ∀ x, u x ≠ 0 → S x) (x : A) : u x ≤ roof S U x := by
  by_cases hx : u x = 0
  · rw [hx]
    exact roof_nn _ hp _
  rw [roof,flag_yes (hs x hx),mul_one]
  exact hu x

end Turn

end CoulombBEC
