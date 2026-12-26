module

public import CoulombBEC.CloudResidue
public import CoulombBEC.BroadSignal
public import CoulombBEC.CappedGreen

/-!
# A bounded reference potential agreeing pointwise with the far Coulomb kernel
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ρ : ℝ} {x : Site}

def centerKernel (b : Box) (z : Site) := fineSignal b.side z - fullOffset b

theorem center_cont (hl : 1 < b.side/2) : Continuous (centerKernel b) :=
  (siteConv_cont (cont_int (μ:=volume) (oneCloud_cont hl))
    (cloudPDF_cont probeRadius_pos b.side)).sub continuous_const

theorem center_even (b : Box) (x : Site) : centerKernel b (-x) = centerKernel b x := by
  have hh : ∀ z, oneCloud b.side (-z) = oneCloud b.side z := rowCloud_even b.side_pos false
  rw [centerKernel,fineSignal,siteConv_even hh (cloudPDF_even _ _)]
  rfl

theorem center_far (hl : 1 < b.side/2) (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hx : 2 < siteRadius b.side x) : cappedGreen b.side ρ x = centerKernel b x := by
  let w := fun y ↦ max (siteRadius b.side y - 2) 0
  let U := fun y ↦ w y * (cappedGreen b.side ρ y - centerKernel b y)
  have hc : Continuous U := (((siteRadius_cont b.side).sub continuous_const).max
    continuous_const).mul ((cappedGreen_cont b.side_pos hr).sub (center_cont hl))
  have hz : U =ᵐ[volume] (fun _ ↦ 0) := by
    filter_upwards [point_decomposition hl] with y hy
    rcases le_or_gt (siteRadius b.side y) 2 with h|h
    · unfold U w
      rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
    unfold U centerKernel
    rw [cappedGreen_match (by linarith only [h,hu]),hy,shortCharge_far b.side_pos h.le,
      add_zero,sub_self,mul_zero]
  have he : U x = 0 := congrFun ((hc.ae_eq_iff_eq volume continuous_const).mp hz) x
  have hp : 0 < w x := lt_of_lt_of_le (sub_pos.mpr hx) (le_max_left _ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')

def offsetSize := neutralMass 1 + neutralMass probeRadius
theorem offsetSize_pos : 0 < offsetSize :=
  add_pos (neutralMass_pos zero_lt_one) (neutralMass_pos probeRadius_pos)

theorem offset_small (hl : 1 ≤ b.side) : |fullOffset b| ≤ offsetSize := by
  change |offsetSize / b.volume| ≤ _
  rw [abs_of_pos (div_pos offsetSize_pos b.vol_pos)]
  exact div_le_self offsetSize_pos.le (one_le_pow₀ hl)

theorem center_bounds (hl : 1 < b.side/2) (x : Site) :
    |centerKernel b x| ≤ cloudConstant 0 + offsetSize := by
  have hh := (fineSignal_band hl).bound b.side_pos zero_lt_one x
  simp only [one_pow,div_one,one_mul] at hh
  exact (abs_sub _ _).trans (add_le_add hh (offset_small (by linarith)))

end CoulombBEC
