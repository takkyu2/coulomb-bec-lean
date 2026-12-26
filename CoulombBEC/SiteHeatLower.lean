module

public import CoulombBEC.HeatPushforward
public import CoulombBEC.RadialTorus

/-!
# Positive heat density and one-image lower bound at every displacement
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {ℓ s : ℝ}

theorem siteHeat_lower_test (hl : 0 < ℓ) (hs : 0 < s)
    {f : Site → ℝ} (hf : Continuous f) (hf₀ : ∀ z, 0 ≤ f z) :
    (∫ z, exp (-(4*s)⁻¹ * siteRadius ℓ z ^ 2) * f z) ≤
      (ℓ^3)⁻¹ * heatMass s * (∫ z, siteHeat ℓ s z * f z) := by
  let G (x : Space) := euclidHeat s x * f (shiftBy ℓ x)
  have hG : Integrable G volume :=
    (euclidHeat_int hs).mul_bdd (hf.comp (shiftBy_cont _)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (⟨f,hf⟩ : C(Site,ℝ)).norm_coe_le_norm (shiftBy ℓ x))
  let g (x : Three → ℝ) := G (ℓ • (WithLp.toLp 2 x : Space))
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Three → ℝ)) :=
    PiLp.volume_preserving_toLp Three
  have hg : Integrable g volume :=
    hmp.integrable_comp_of_integrable (hG.comp_smul hl.ne')
  rw [mul_assoc,siteHeat_push hl hs hf,UnitAddTorus.integral_preimage _ (fun _ ↦ -1/2)]
  refine le_of_eq_of_le (b := ∫ x in centeredCube, g x) (setIntegral_congr_fun cube_meas ?_) ?_
  · intro x hx
    have hv : shiftBy ℓ (ℓ • (WithLp.toLp 2 x : Space)) =
        fun i ↦ (x i:UnitAddCircle) := by
      funext i
      simp [shiftBy,mul_div_cancel_left₀ _ hl.ne']
    dsimp only [g,G,euclidHeat]
    rw [hv,norm_smul,Real.norm_eq_abs,abs_of_pos hl,siteRadius_center hl hx]
  refine (setIntegral_le_integral hg
    (ae_of_all _ fun x ↦ mul_nonneg (euclidHeat_pos _ _).le (hf₀ _))).trans_eq ?_
  refine (hmp.integral_comp' (fun x ↦ G (ℓ • x))).trans ?_
  rw [Measure.integral_comp_smul_of_nonneg volume G ℓ (hR := hl.le)]
  simp [Space,G]

theorem site_nonneg_of_tests {w : Site → ℝ} (hw : Continuous w)
    (h : ∀ f : Site → ℝ, Continuous f → (∀ z, 0 ≤ f z) → 0 ≤ ∫ z, w z * f z)
    (z : Site) : 0 ≤ w z := by
  let f : Site → ℝ := fun x ↦ max (-w x) 0
  have hf : Continuous f := hw.neg.max continuous_const
  have hn x : 0 ≤ f x := le_max_right _ _
  have he (x) : w x * f x = -(f x ^ 2) := by
    unfold f
    rcases le_total 0 (-w x) with hl | hl
    · rw [max_eq_left hl]; ring
    · rw [max_eq_right hl]; ring
  have hb := h f hf hn
  simp_rw [he,integral_neg] at hb
  have hi : (∫ x, f x^2) = 0 :=
    le_antisymm (by linarith only [hb]) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hp := hf.pow 2
  have ha := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ sq_nonneg (f x)) (cont_int hp)).mp hi
  have hz : f z^2 = 0 := congrFun ((hp.ae_eq_iff_eq volume continuous_const).mp ha) z
  have : -w z ≤ f z := le_max_left _ _
  nlinarith [hn z]

theorem siteHeat_lower (hl : 0 < ℓ) (hs : 0 < s) (z : Site) :
    exp (-(4*s)⁻¹ * siteRadius ℓ z ^ 2) ≤ (ℓ^3)⁻¹ * heatMass s * siteHeat ℓ s z := by
  let u := fun z ↦ (ℓ^3)⁻¹ * heatMass s * siteHeat ℓ s z
  let v := fun z ↦ exp (-(4*s)⁻¹ * siteRadius ℓ z ^ 2)
  have hu : Continuous u := continuous_const.mul (siteHeat_cont hl hs)
  have hv : Continuous v := by unfold v; fun_prop
  refine sub_nonneg.mp (site_nonneg_of_tests (hu.sub hv) ?_ z)
  intro f hf hp
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (f:=fun z ↦ u z * f z) (g:=fun z ↦ v z * f z)
    (cont_int (hu.mul hf)) (cont_int (hv.mul hf))]
  apply sub_nonneg.mpr
  unfold u
  simp_rw [mul_assoc ((ℓ^3)⁻¹ * heatMass s),integral_const_mul]
  exact siteHeat_lower_test hl hs hf hp

theorem siteHeat_pos (hl : 0 < ℓ) (hs : 0 < s) (z : Site) : 0 < siteHeat ℓ s z :=
  pos_of_mul_pos_right ((exp_pos _).trans_le (siteHeat_lower hl hs z))
    (mul_nonneg (by positivity) (heatMass_pos hs).le)

end CoulombBEC
