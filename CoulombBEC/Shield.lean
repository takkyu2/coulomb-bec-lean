module

public import CoulombBEC.CappedIncidence

/-!
# A summable fourth-power tail including the diagonal and the full inner ball
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real Set
variable {ℓ R : ℝ}

def shield (ℓ R : ℝ) (z : Site) :=
  (R^4)⁻¹ * (if siteRadius ℓ z ≤ 2*R then 1 else 0) + fourthTail ℓ (2*R) z

def shieldMass (R : ℝ) := 32*π / (3*R) + (4*π+64)/(2*R)

theorem shield_nn (ℓ R : ℝ) (z : Site) : 0 ≤ shield ℓ R z := by
  unfold shield
  exact add_nonneg (by split <;> positivity) (fourthTail_nn _ _ _)

theorem shield_tail (ℓ R : ℝ) (z : Site) : fourthTail ℓ (2*R) z ≤ shield ℓ R z := by
  unfold shield
  exact le_add_of_nonneg_left (by split <;> positivity)

theorem shield_cap (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/8) (z : Site) :
    shield ℓ R z ≤ 2/R^4 := by
  have hh := tailSlice_cap hl (by positivity : 0 < 2*R) (by linarith) z
  unfold tailSlice at hh
  have hv : fourthTail ℓ (2*R) z ≤ (R^4)⁻¹ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*R)^2)
    refine hh.trans ?_
    field_simp
    norm_num
  unfold shield
  refine (add_le_add (show _ ≤ (R^4)⁻¹ by split <;> simp; positivity) hv).trans_eq ?_
  ring

theorem full_ball (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) :
    IntBudget volume (fun z : Site ↦ if siteRadius ℓ z ≤ R then 1 else 0) (ballMass ℓ R 2) := by
  have hv : (∫ z : Site, if siteRadius ℓ z ≤ R then (1:ℝ) else 0) = ballMass ℓ R 2 := by
    rw [← ballKernel_integral hl hr hs 2]
    unfold ballKernel
    rw [site_radial hl (fun r ↦ if r ≤ R then 1 else 0)
      (fun _ h ↦ ite_eq_right (by linarith)),site_radial hl (ballPower R 2)
      (fun r h ↦ indicator_of_notMem (show r ∉ Ioc 0 R from fun ht ↦ (hs.trans_le h).not_ge ht.2) _)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r hn ↦ ?_
    change 0 < r at hn
    by_cases hu : r ≤ R
    · simp [ballPower,hn,hu,hn.ne']
    simp [ballPower,hu]
  exact ⟨Integrable.of_integral_ne_zero (hv.trans_ne (ballMass_pos hl hr 2).ne'),hv.le⟩

theorem shield_integral (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/8) :
    IntBudget volume (shield ℓ R) (shieldMass R / ℓ^3) := by
  have ht : IntBudget volume (fourthTail ℓ (2*R)) ((4*π+64)/(ℓ^3*(2*R))) :=
    fourthTail_integral hl (by positivity) (by linarith)
  have hb := full_ball hl (by positivity : 0 < 2*R) (by linarith)
  refine (((hb.scale (by positivity : 0 ≤ (R^4)⁻¹)).add ht).weaken ?_)
  unfold shieldMass ballMass
  push_cast
  exact le_of_eq (by field_simp; ring)

end CoulombBEC
