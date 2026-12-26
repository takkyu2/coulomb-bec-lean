module

public import CoulombBEC.TallyEdge

/-!
# Static second moment at finite volume for arbitrary continuous centered profiles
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

theorem second (h : Ground b ψ) (hf : RealWave F ψ) (hu : Continuous U)
    (hz : siteCoeff U 0 = 0) {K : ℝ} (hk : Band b.side U K) :
    expect F (fun X ↦ ‖accumulated U X‖^2) ≤
      (b.N:ℝ)*((∫ z, ‖U z‖^2) + K * (b.volume * chargeError b ψ)) := by
  let H (p : Wave) (X : Torus b.N) := ‖siteCoeff U p‖^2 * ‖densityValue p X * F X‖^2
  have hi (p) : Integrable (H p) := (normSq_int (hf.density p).lp).const_mul _
  have he (p) : (∫ X, H p X) = ‖siteCoeff U p‖^2 * mass (densityMode p ψ) := by
    rw [← (hf.density p).mass_eq,normSq,← integral_const_mul]
  have ht := majorant_sum h hu K
  have hs : Summable (fun p ↦ ∫ X, ‖H p X‖) := by
    apply ht.summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    intro p
    have hp (X) : ‖H p X‖ = H p X := Real.norm_of_nonneg (by unfold H; positivity)
    simp only [hp,he]
    exact majorant b ψ hz hk p
  rw [← invariant h hf hu]
  have hm (X : Torus b.N) : (∫ z, ‖accumulated U (X+coShift b.N z)‖^2 * ‖F X‖^2) =
      ∑' p, H p X := (tally_parseval hu X (F X)).tsum_eq.symm
  simp_rw [hm]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  have hu' : Summable (fun p ↦ ∫ X, H p X) := by
    simp_rw [he]
    exact ht.summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (mass_nonneg _))
      (majorant b ψ hz hk)
  exact hasSum_le (fun p ↦ (he p).le.trans (majorant b ψ hz hk p)) hu'.hasSum ht

end Fluct

end CoulombBEC
