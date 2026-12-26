module

public import CoulombBEC.Locality

/-!
# Connectedness estimate for a fixed finite box
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {F : FieldFn N}

theorem free_gap (hℓ : 0 < ℓ) {k : Config N} (hk : k ≠ 0) :
    mesh ℓ ^ 2 ≤ free ℓ k := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  exact (pow_le_pow_left₀ (mesh_pos hℓ).le (mesh_le_norm (mesh_pos hℓ) hi) 2).trans
    (energy_le_free ℓ k i)

/-- This ℓ-dependent estimate is used only for simplicity of a fixed-box eigenvalue. -/
theorem fixed_poincare (hℓ : 0 < ℓ) (hf : FiniteEnergy ℓ F) :
    mesh ℓ ^ 2 * normSq (fun x ↦ F x - fc F 0) ≤ positionKinetic ℓ F := by
  let G : FieldFn N := fun x ↦ F x - fc F 0
  have hG : MemLp G 2 volume := hf.1.sub (memLp_const _)
  rw [← (fourier_mass hG).tsum_eq,← tsum_mul_left]
  refine ((fourier_mass hG).summable.mul_left _).tsum_le_tsum (fun k ↦ ?_) hf.2
  dsimp only [G]
  rw [fc_sub hf.1 (memLp_const _)]
  by_cases hk : k = 0
  · simp [hk]
  rw [fc_const_ne _ hk, sub_zero]
  exact mul_le_mul_of_nonneg_right (free_gap hℓ hk) (sq_nonneg _)

end CoulombBEC
