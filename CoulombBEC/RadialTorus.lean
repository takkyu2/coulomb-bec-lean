module

public import CoulombBEC.SiteRadius
public import CoulombBEC.Radial

/-!
# Normalized Haar integration of short-range radial kernels in the physical coordinates
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Real

namespace CoulombBEC

open scoped ENNReal

variable {ℓ : ℝ}

theorem cube_meas : MeasurableSet centeredCube :=
  MeasurableSet.univ_pi' (fun _ ↦ measurableSet_Ioc)

theorem cube_contains {x : Three → ℝ} (hx : ‖(WithLp.toLp 2 x : Space)‖ < 1/2) :
    x ∈ centeredCube := by
  intro i
  have h := (PiLp.norm_apply_le (WithLp.toLp 2 x) i).trans_lt hx
  rw [WithLp.ofLp_toLp,Real.norm_eq_abs,abs_lt] at h
  constructor <;> linarith

theorem short_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hl : 0 < ℓ) (f : ℝ → Site → E) (hs : ∀ r, ℓ/2 ≤ r → ∀ z, f r z = 0) :
    (∫ z : Site, f (siteRadius ℓ z) z) =
      (ℓ^3)⁻¹ • ∫ x : Space, f ‖x‖ (shiftBy ℓ x) := by
  let G (x : Space) := f ‖x‖ (shiftBy ℓ x)
  let g (x : Three → ℝ) := G (ℓ • (WithLp.toLp 2 x : Space))
  have he (x : Three → ℝ) : g x =
      f (ℓ * ‖(WithLp.toLp 2 x : Space)‖) (fun i ↦ (x i : UnitAddCircle)) := by
    have hv : shiftBy ℓ (ℓ • (WithLp.toLp 2 x : Space)) =
        fun i ↦ (x i:UnitAddCircle) := by
      funext i
      simp [shiftBy,mul_div_cancel_left₀ _ hl.ne']
    unfold g G
    rw [hv,norm_smul,Real.norm_eq_abs,abs_of_pos hl]
  rw [UnitAddTorus.integral_preimage _ (fun _ ↦ -1/2)]
  refine Eq.trans (b := ∫ x in centeredCube, g x) (setIntegral_congr_fun cube_meas ?_) ?_
  · intro x hx
    dsimp only
    rw [he,siteRadius_center hl hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := g) (s := centeredCube) ?_]
  · have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Three → ℝ)) :=
      PiLp.volume_preserving_toLp Three
    refine (hmp.integral_comp' (fun x ↦ G (ℓ • x))).trans ?_
    rw [Measure.integral_comp_smul_of_nonneg volume G ℓ (hR := hl.le)]
    simp [Space,G]
  · intro x hx
    rw [he]
    refine hs _ ?_ _
    have h := le_of_not_gt (mt (cube_contains (x := x)) hx)
    linarith [mul_le_mul_of_nonneg_left h hl.le]

theorem site_radial (hl : 0 < ℓ) (f : ℝ → ℝ) (hs : ∀ r, ℓ/2 ≤ r → f r = 0) :
    (∫ z : Site, f (siteRadius ℓ z)) =
      4 * π / ℓ^3 * ∫ r : ℝ in Ioi 0, r^2 * f r := by
  rw [short_integral hl (fun r _ ↦ f r) (fun r hr _ ↦ hs r hr),radial_space]
  simp only [smul_eq_mul]
  ring

end CoulombBEC
