module

public import CoulombBEC.MaskFloor

/-!
# From a locally comparable continuous weight to a smooth majorant
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {s K : ℝ} {a : J → Site} {μ : J → ℝ}
    {g : Site → ℝ}

/-- Unnormalized sum of sampled colors. The input is in (0, 1/4]. -/
def painted (ℓ : ℝ) (a : J → Site) (μ : J → ℝ) (g : Site → ℝ) (x : Site) :=
  ∑ y, g (a y) * (μ y * smearKernel ℓ 1 (x - a y))

theorem painted_cont (ℓ : ℝ) (a : J → Site) (μ : J → ℝ) (g : Site → ℝ) :
    Continuous (painted ℓ a μ g) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (continuous_const.mul ((smear_cont zero_lt_one _).comp (continuous_id.sub continuous_const)))

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem paint_half (hh : ∀ x, g x ≤ 1/4) (x : Site) : painted b.side a μ g x ≤ 1/2 := by
  have hp := mul_le_mul_of_nonneg_left (m.norm1 x).2 (by norm_num : (0:ℝ) ≤ 1/4)
  refine le_trans ?_ (hp.trans_eq (by norm_num))
  rw [sampleMass,mul_sum]
  exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hh _)
    (mul_nonneg (m.pos _).le (smear_bounds zero_lt_one _ _).1)

theorem paint_bounds (hk : 1 ≤ K) (hc : ComparableWeight b.side K g)
    (hn : ∀ z, 0 < g z) (x : Site) :
    g x ≤ 2*K * painted b.side a μ g x ∧ painted b.side a μ g x ≤ 2*K * g x := by
  have hn' := (hn x).le
  have hk' := zero_le_one.trans hk
  have hm (y) (hy : smearKernel b.side 1 (x-a y) ≠ 0) :
      siteRadius b.side (x-a y) ≤ 1 :=
    le_of_not_ge fun hz ↦ hy (smearRad_far zero_lt_one hz)
  constructor
  · have hs := mul_le_mul_of_nonneg_left (m.norm1 x).1 (by positivity : 0 ≤ 2*g x)
    refine le_trans (le_of_eq (by ring)) (hs.trans ?_)
    rw [sampleMass,painted,mul_sum,mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    by_cases hy : smearKernel b.side 1 (x-a y) = 0
    · simp [hy]
    rw [← mul_assoc (2*K) (g _),mul_assoc 2 K]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc _ _ (hm y hy)) zero_le_two)
      (mul_nonneg (m.pos _).le (smear_bounds zero_lt_one _ _).1)
  have hs := mul_le_mul_of_nonneg_left (m.norm1 x).2 (mul_nonneg hk' hn')
  refine le_trans ?_ (hs.trans_eq (by ring))
  rw [sampleMass,mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  by_cases hy : smearKernel b.side 1 (x-a y) = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_right (hc _ _ ((radius_flip _ _ _).trans_le (hm y hy)))
    (mul_nonneg (m.pos _).le (smear_bounds zero_lt_one _ _).1)

theorem paint_pos (hk : 1 ≤ K) (hc : ComparableWeight b.side K g)
    (hn : ∀ z, 0 < g z) (x : Site) : 0 < painted b.side a μ g x :=
  pos_of_mul_pos_right ((hn x).trans_le (m.paint_bounds hk hc hn x).1) (by linarith only [hk])

end SpatialRule

end CoulombBEC
