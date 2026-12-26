module

public import CoulombBEC.TallyInvariance
public import CoulombBEC.ElectricDerivative
public import CoulombBEC.StaticDeficit

/-!
# Bounding the static structure factor under a centered profile
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

variable {K : ℝ}

def Band (ℓ : ℝ) (U : Site → ℂ) (K : ℝ) :=
  ∀ p, energy ℓ p * ‖siteCoeff U p‖^2 ≤ K

theorem majorant (b : Box) (ψ : Amp b.N) (hz : siteCoeff U 0 = 0)
    (hk : Band b.side U K) (p : Wave) :
    ‖siteCoeff U p‖^2 * mass (densityMode p ψ) ≤
      (b.N:ℝ) * (‖siteCoeff U p‖^2 + K * |excess b ψ p|) := by
  by_cases hp : p = 0
  · simp [hp,hz,excess,energy]
  have hh : targetS b.side p ≤ 1 :=
    (div_le_one (peak_pos _ _)).mpr (plasma_gt_sq _).le
  have he : structureFactor p ψ ≤ 1 + energy b.side p * |excess b ψ p| := by
    have hn := energy_pos b.side_pos hp
    have ht := mul_le_mul_of_nonneg_left (le_abs_self (excess b ψ p)) hn.le
    rw [excess,mul_div_cancel₀ _ hn.ne'] at ht
    rw [excess]
    linarith only [ht,hh]
  have ht := mul_le_mul_of_nonneg_left he (sq_nonneg ‖siteCoeff U p‖)
  have hr := mul_le_mul_of_nonneg_right (hk p) (abs_nonneg (excess b ψ p))
  have hg : ‖siteCoeff U p‖^2 * structureFactor p ψ ≤
      ‖siteCoeff U p‖^2 + K * |excess b ψ p| := by linarith only [ht,hr]
  rw [structureFactor,← mul_div_assoc,div_le_iff₀' b.num_pos] at hg
  exact hg

theorem majorant_sum (h : Ground b ψ) (hu : Continuous U) (K : ℝ) :
    HasSum (fun p ↦ (b.N:ℝ) * (‖siteCoeff U p‖^2 + K * |excess b ψ p|))
      ((b.N:ℝ)*((∫ z, ‖U z‖^2) + K * (b.volume * chargeError b ψ))) := by
  rw [chargeError,mul_div_cancel₀ _ b.vol_pos.ne']
  exact ((parseval hu).add ((excess_sum h).summable.abs.hasSum.mul_left K)).mul_left _

end Fluct

end CoulombBEC
