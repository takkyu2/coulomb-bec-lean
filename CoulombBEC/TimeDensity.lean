module

public import CoulombBEC.LongMoment
public import CoulombBEC.FieldAmplitude

/-!
# Density moment at every time, uniformly in the number of pulses
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] [Nonempty Q] {b : Box} {τ A L E : ℝ}
    {F : FieldFn b.N} {f : Amp b.N} {z : Q → Site}

omit [Nonempty Q] in
theorem localDensity_sum (b : Box) (z : Q → Site) (X : Torus b.N) :
    (∑ q, localDensity b (z q) X) = siteTally (halfPile b.side 3 z) X / b.density := by
  simp only [localDensity,← sum_div,siteTally,halfPile]
  rw [sum_comm]

theorem Ground.density_moment (h : Ground b f) (hF : RealWave F f)
    (p : Pricing) (hl : 40 < b.side/2) (hd : 1 ≤ b.density)
    (ha : AreaCount b.side L z) (hA : 0 ≤ A) (hd' : A ≤ b.density) :
    expect F (fun X ↦ exp (A * ∑ q, localDensity b (z q) X)) ≤
      2 * exp (A * pilePrice p L * Fintype.card Q) := by
  have hh := h.pile_moment hF p hl hd ha (div_nonneg hA b.density_pos.le)
    ((div_le_one b.density_pos).mpr hd')
  simp_rw [localDensity_sum,← mul_div_assoc,← div_mul_eq_mul_div]
  rw [show A / b.density * (pilePrice p L * b.density * Fintype.card Q) =
    A * pilePrice p L * Fintype.card Q by have := b.density_pos; field_simp] at hh
  exact hh

theorem Ground.time_density (h : Ground b f) (hF : RealWave F f)
    (p : Pricing) (hl : 40 < b.side/2) (hd : 1 ≤ b.density) (ha : AreaCount b.side L z)
    (hA : 0 ≤ A) (hd' : A ≤ b.density) (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ E F, ∀ k : Fin (j.n+2), j.average E
      (fun y ↦ exp (A * ∑ q, localDensity b (z q) (meshConfig (y k)))) ≤
      3 * exp (A * pilePrice p L * Fintype.card Q) := by
  have hu := h.density_moment hF p hl hd ha hA hd'
  have hc : Continuous (fun X ↦ exp (A * ∑ q, localDensity b (z q) X)) :=
    (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ localDensity_cont _ _)).rexp
  filter_upwards [grid_marginal hF.lp (hF.mass_eq.trans h.2.2.1) hc hτ ht
    (exp_pos (A * pilePrice p L * Fintype.card Q))] with j hh k
  have h₁ := (le_abs_self _).trans (hh k)
  linarith only [h₁,hu]

end CoulombBEC
