module

public import CoulombBEC.TallySpectrum

/-!
# Separating the profile and the density mode in the translated tally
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

theorem accumulated_cont (hu : Continuous U) : Continuous (accumulated (N:=N) U) :=
  continuous_finsetSum _ fun i _ ↦ hu.comp (continuous_site i)

theorem shifted_cont (hu : Continuous U) (X : Torus N) :
    Continuous fun z ↦ accumulated U (X+coShift N z) := by
  simp_rw [shifted]
  exact continuous_finsetSum _ fun i _ ↦ hu.comp (continuous_id.add continuous_const)

theorem tally_coeff (hu : Continuous U) (X : Torus N) (p : Wave) :
    siteCoeff (fun z ↦ accumulated U (X+coShift N z)) p =
      densityValue p X * siteCoeff U p := by
  simp only [siteCoeff,shifted,mul_sum,densityValue,character_kick,sum_mul]
  have ht (i : Fin N) : Integrable (fun z ↦ waveFn (-p) z * U (z+site X i)) :=
    ((waveFn (-p)).continuous.mul (hu.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ ↦ ht i)]
  exact sum_congr rfl fun i _ ↦ coeff_shift U (site X i) p

theorem tally_parseval (hu : Continuous U) (X : Torus N) (w : ℂ) :
    HasSum (fun p ↦ ‖siteCoeff U p‖^2 * ‖densityValue p X*w‖^2)
      (∫ z, ‖accumulated U (X+coShift N z)‖^2 * ‖w‖^2) := by
  rw [integral_mul_const]
  refine ((parseval (shifted_cont hu X)).mul_right (‖w‖^2)).congr_fun fun p ↦ ?_
  rw [tally_coeff hu,norm_mul,norm_mul,mul_pow,mul_pow]
  ring

end Fluct

end CoulombBEC
