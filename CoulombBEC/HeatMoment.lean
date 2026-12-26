module

public import CoulombBEC.HeatPushforward

/-!
# Exponential increment control independent of the box and of the mesh
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {ℓ s : ℝ}

theorem siteRadius_shift_le (hl : 0 < ℓ) (x : Space) : siteRadius ℓ (shiftBy ℓ x) ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [radius_sq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg hl.le (norm_nonneg _))
  have hu (r : ℝ) : ‖(r : UnitAddCircle)‖ ≤ |r| := by
    rcases le_total |r| (|(1:ℝ)| / 2) with hr|hr
    · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hr).le
    · exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans hr
  refine (mul_le_mul_of_nonneg_left (hu (x i / ℓ)) hl.le).trans_eq ?_
  rw [abs_div,abs_of_pos hl,mul_div_cancel₀ _ hl.ne',Real.norm_eq_abs]

def stepGrowth (ℓ s : ℝ) (z : Site) := exp ((8*s)⁻¹ * siteRadius ℓ z^2)

theorem stepGrowth_cont (ℓ s : ℝ) : Continuous (stepGrowth ℓ s) := by
  unfold stepGrowth
  fun_prop

theorem heat_growth_bound (hl : 0 < ℓ) (hs : 0 < s) :
    (∫ z, siteHeat ℓ s z * stepGrowth ℓ s z) ≤ 4 := by
  apply le_of_mul_le_mul_left _ (heatMass_pos hs)
  rw [siteHeat_push hl hs (stepGrowth_cont _ _)]
  have hf := stepGrowth_cont ℓ s
  have hi := (euclidHeat_int hs).mul_bdd
    (hf.comp (shiftBy_cont ℓ)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (⟨_,hf⟩ : C(Site,ℝ)).norm_coe_le_norm (shiftBy ℓ x))
  have ht : 0 < 2*s := by positivity
  refine (integral_mono hi (euclidHeat_int ht) ?_).trans ?_
  · intro x
    dsimp only [Function.comp_apply,euclidHeat,stepGrowth]
    rw [← exp_add,exp_le_exp]
    have hr := pow_le_pow_left₀ (radius_nn hl _) (siteRadius_shift_le hl x) 2
    field_simp
    linarith only [hr]
  rw [euclidHeat_mass ht,heatMass,heatMass,sqrt_mul zero_le_two,mul_pow]
  have h : √2 ^ 3 ≤ (4:ℝ) := by
    rw [pow_succ,sq_sqrt zero_le_two]
    nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  nlinarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ (√(4*π))^3 * (√s)^3 by positivity)]

end CoulombBEC
