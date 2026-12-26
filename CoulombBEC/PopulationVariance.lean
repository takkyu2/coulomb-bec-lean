module

public import CoulombBEC.SampledVariance

/-!
# Applying the structure-factor estimate before the profile approximation limit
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

variable {τ E K U' ε : ℝ}

theorem Weight.variance_grid (h : Weight b.side u K U') (hg : Ground b ψ)
    (hf : RealWave F ψ) (hτ : 0 < τ) (ht : τ ≤ 1) (he : 0 < ε) :
    ∀ᶠ j in refinements b τ E F, Turn.variation (normalized j.m u) (j.arrival E) ≤
      (U'/b.volume + K * chargeError b ψ + ε) / b.density := by
  have hm := hf.mass_eq.trans hg.2.2.1
  exact (h.variance_limit hf.lp hm hτ ht).eventually_le_const
    ((variance_bound hg hf h).trans_lt
      (div_lt_div_of_pos_right (lt_add_of_pos_right _ he) b.density_pos))

theorem Weight.mean (h : Weight b.side u K U') :
    ∀ᶠ j in refinements b τ E F, 1/2 ≤ normalizer j.m u ∧ normalizer j.m u ≤ 2 := by
  have hh := h.sample.comp (grid_space b τ E F)
  filter_upwards [hh.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hh.eventually_le_const (by norm_num : (1:ℝ) < 2)] with j hj hk
  exact ⟨hj.le,hk⟩

theorem Weight.weights {m : ℕ+} (h : Weight b.side u K U')
    (hn : 1/2 ≤ normalizer m u) :
    (∀ x, 0 ≤ normalized m u x) ∧ (𝔼 x, normalized m u x) = 1 ∧
      ∀ x, normalized m u x ≤ 2*U' := by
  have hp : 0 < normalizer m u := by linarith
  have hx : (normalizer m u)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  exact ⟨fun _ ↦ mul_nonneg (inv_nonneg.mpr hp.le) (h.nn _),normalized_mean hp,
    fun _ ↦ mul_le_mul hx (h.ceiling _) (h.nn _) zero_le_two⟩

end Fluct

end CoulombBEC
