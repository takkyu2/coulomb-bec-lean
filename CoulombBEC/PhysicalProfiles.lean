module

public import CoulombBEC.SparseStrain

/-!
# Radial bumps and the annular patch of the inverse radius
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ s R ε r : ℝ} {i j : Fin N} {X : Torus N}

def bumpShape (x : Space) := unitCore ‖x‖
def coordShape (a : Three) (x : Space) := bumpShape x * x a
def ringShape (x : Space) := radQuot (cutProfile 1 - cutProfile (1/8)) ‖x‖

theorem cut_unit (r : ℝ) : cutProfile 1 r = unitCore r := by
  simp [cutProfile,stretchProfile]

theorem radial_smooth {f : ℝ → ℝ} {c : ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : f =ᶠ[𝓝 0] fun _ ↦ c) :
    ContDiff ℝ ∞ (fun x : Space ↦ f ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have ht : Tendsto (fun y : Space ↦ ‖y‖) (𝓝 0) (𝓝 0) :=
      by simpa only [norm_zero] using continuous_norm.tendsto (0 : Space)
    exact (contDiffAt_const (c := c)).congr_of_eventuallyEq (hc.comp_tendsto ht)
  exact hf.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

theorem bump_local : LocalShape bumpShape := by
  refine ⟨radial_smooth unitCore_flat.smooth unitCore_flat.flat,fun x hx ↦ ?_⟩
  rw [bumpShape,← cut_unit,cut_zero zero_lt_one hx.le]

theorem coord_local (a : Three) : LocalShape (coordShape a) := by
  refine ⟨bump_local.smooth.mul (by fun_prop),fun x hx ↦ ?_⟩
  rw [coordShape,bump_local.support x hx,zero_mul]

theorem ring_local : LocalShape ringShape := by
  have hs := ((cut_flat zero_lt_one).subtract (cut_flat (by norm_num : (0:ℝ) < 1/8))).over
  refine ⟨radial_smooth hs.smooth hs.small,fun x hx ↦ ?_⟩
  rw [ringShape,radQuot,Pi.sub_apply,cut_zero zero_lt_one hx.le,
    cut_zero (by norm_num : (0:ℝ) < 1/8) (by linarith),sub_zero,zero_div]

theorem ring_exact {x : Space} (hu : 1/8 ≤ ‖x‖) (hv : ‖x‖ ≤ 1/2) :
    ringShape x = ‖x‖⁻¹ := by
  rw [ringShape,radQuot,Pi.sub_apply,cut_one zero_lt_one (norm_nonneg _) hv,
    cut_zero (by norm_num : (0:ℝ) < 1/8) hu,sub_zero,one_div]

theorem bump_value (hl : 0 < ℓ) (hs : 0 < s) (i j : Fin N) (X : Torus N) :
    scaledShape ℓ s i j bumpShape X = cutProfile s (sep ℓ i j X) := by
  rw [scaledShape,bumpShape,scaled_norm hl hs,cutProfile,stretchProfile,inv_mul_eq_div,sep]

theorem bump_active (hl : 0 < ℓ) (hs : 0 < s) (hx : sep ℓ i j X < s/2) :
    scaledShape ℓ s i j bumpShape =ᶠ[𝓝 X] fun _ ↦ 1 := by
  have hc : Continuous (sep ℓ i j) := pair_radius_cont _ _ _
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with Y hy
  rw [bump_value hl hs,cut_one hs (sep_nn hl i j Y) (le_of_lt hy)]

end CoulombBEC
