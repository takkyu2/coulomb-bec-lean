module

public import CoulombBEC.CappedCost

/-!
# Removal of the core cap in essential supremum norm at fixed positive step
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {s ρ ε : ℝ}

def boltzWeight (b : Box) (E s : ℝ) (X : Torus b.N) := exp (s*(E-pointEnergy b X))

def capWeight (b : Box) (E s ρ : ℝ) (X : Torus b.N) := exp (s*(E-cappedEnergy b ρ X))

theorem capWeight_cont (b : Box) (E s : ℝ) (hr : 0 < ρ) :
    Continuous (capWeight b E s ρ) :=
  Real.continuous_exp.comp (continuous_const.mul
    (continuous_const.sub (cappedEnergy_cont b hr)))

theorem capWeight_bdd (hl : 1 < b.side/2) (E ρ : ℝ) (hs : 0 < s) (X : Torus b.N) :
    capWeight b E s ρ X ≤ exp (s*(E+capBase b)) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [cap_floor hl ρ X]) hs.le)

theorem capWeight_limit (hl : 1 < b.side/2) (E : ℝ) (hs : 0 < s) (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᵐ X, |capWeight b E s ρ X - boltzWeight b E s X| ≤ ε := by
  let c := (4*b.density)⁻¹ / (4*π)
  have hc : 0 < c := by unfold c; have := b.density_pos; positivity
  have hbig : ∀ᶠ ρ in 𝓝[>] (0:ℝ), E + capBase b - log ε / s ≤ c * ρ⁻¹ :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hc).eventually
      (eventually_ge_atTop _)
  filter_upwards [hbig,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono
    nhdsWithin_le_nhds] with ρ hρ hr
  filter_upwards [clearance_ae b.side_pos] with X hx
  by_cases hw : Clearance b.side (ρ/2) X
  · simp only [capWeight,boltzWeight,cappedEnergy_match hw,sub_self,abs_zero,he.le]
  have hm : boltzWeight b E s X ≤ capWeight b E s ρ X :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (cappedEnergy_le _ hx)) hs.le)
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  apply le_trans (sub_le_self _ (show 0 ≤ boltzWeight b E s X from (exp_pos _).le))
  apply (Real.le_log_iff_exp_le he).mp
  rw [mul_comm,← le_div_iff₀ hs]
  have hb := cap_barrier hl hr.le hw
  rw [show (4*b.density)⁻¹ * (1/ρ/(4*π)) = c * ρ⁻¹ by unfold c; rw [one_div];ring] at hb
  linarith only [hρ,hb]

end CoulombBEC
