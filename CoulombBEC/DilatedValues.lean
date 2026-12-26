module

public import CoulombBEC.DilatedField

/-!
# Particle samples of gradient and Hessian fields on the moving cutoff scale
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

open MeasureTheory

variable {F : FieldFn b.N}

def price (d R r : ℝ) := 4 * smoothSize R * sampleRate r / d

theorem samples (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hr : 1 ≤ r) (hF : RealWave F ψ) (hu : Summable u) (ha : 0 < A)
    (he : ∀ t, FieldDecay (r*b.side) A u t) :
    IntBudget (positionLaw F) (samplePower b u) (4 * dilatedScale b r A) := by
  have hi (i : Fin b.N) (_ : i ∈ univ) :
      Integrable (fun X ↦ ‖sampleSeries u i X‖^2) (positionLaw F) :=
    (position_int hF.lp).mpr (expect_int hF.lp ((sampleSeries_cont hu i).norm.pow 2))
  refine ⟨integrable_finsetSum univ hi,?_⟩
  unfold samplePower
  rw [integral_finsetSum _ hi]
  exact le_of_tendsto' (tendsto_finsetSum univ (fun i _ ↦ sampleSeries_expect hu hF i))
    fun t ↦ h.dilated_tail hl hd hr ha (he t)

theorem site_sample (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hr : 1 ≤ r) (hF : RealWave F ψ) (hu : Summable u) (he : ∀ t, FieldDecay (r*b.side) (sampleSize b.side R) u t) :
    IntBudget (positionLaw F) (fun X ↦ ∑ i, ‖siteField b u i X‖^2) (b.N * price b.density R r) := by
  have hg := (samples h hl hd hr hF hu (sampleSize_pos b.side_pos R) he).scale
    (sq_nonneg (1 / (2*b.density)))
  simp only [siteField,norm_mul,factor_norm,mul_pow,← mul_sum]
  apply hg.weaken
  have hn := b.num_pos
  have hp := b.side_pos
  unfold dilatedScale sampleSize price Box.density Box.volume
  exact le_of_eq (by field_simp; ring)

end Zoom

end CoulombBEC
