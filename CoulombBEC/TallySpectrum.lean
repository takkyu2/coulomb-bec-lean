module

public import CoulombBEC.PairFrequency
public import CoulombBEC.Fields
public import CoulombBEC.Crowding

/-!
# Parseval identity in the common translation coordinate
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

open UnitAddTorus

theorem parseval (hu : Continuous U) :
    HasSum (fun p ↦ ‖siteCoeff U p‖^2) (∫ z, ‖U z‖^2) := by
  have hf : MemLp U 2 volume := hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := hasSum_sq_mFourierCoeff (hf.toLp U)
  have he (p : Wave) : siteCoeff U p = mFourierCoeff (hf.toLp U) p := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    simp [waveFn,hz]
  simp_rw [he]
  convert hh using 1
  exact integral_congr_ae (hf.coeFn_toLp.symm.mono fun _ hz ↦ congrArg (fun w : ℂ ↦ ‖w‖^2) hz)

theorem coeff_shift (U : Site → ℂ) (z : Site) (p : Wave) :
    siteCoeff (fun x ↦ U (x+z)) p = waveFn p z * siteCoeff U p := by
  rw [siteCoeff,siteCoeff,← integral_add_right_eq_self (fun x ↦ waveFn (-p) x*U x) z,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_translate,← mul_assoc (waveFn p z),
    mul_left_comm (waveFn p z),← wave_add,add_neg_cancel,wave_zero,mul_one]

def accumulated (U : Site → ℂ) (X : Torus N) := ∑ i, U (site X i)

theorem shifted (U : Site → ℂ) (X : Torus N) (z : Site) :
    accumulated U (X + coShift N z) = ∑ i, U (z + site X i) := by
  apply sum_congr rfl
  intro i _
  change U (site X i + z) = _
  rw [add_comm]

end Fluct

end CoulombBEC
