module

public import CoulombBEC.Reality
public import CoulombBEC.ChargeObservable

/-!
# Pointwise positivity of continuous even forms from finite real Fourier tests
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {F G : FieldFn N} {f g : Amp N} {H : Torus N → ℝ}

theorem RealWave.sub (hf : RealWave F f) (hg : RealWave G g) :
    RealWave (fun X ↦ F X - G X) (f - g) := by
  refine ⟨hf.lp.sub hg.lp,fun k ↦ ?_⟩
  rw [fc_sub hf.lp hg.lp,hf.formula,hg.formula,Pi.sub_apply,Complex.ofReal_sub]

theorem Square.cut_error (hf : Square f) (ℓ : ℝ) :
    Tendsto (fun n ↦ mass (f - testCut ℓ n f)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n ↦ mass (f - testCut ℓ n f)) atTop
      (𝓝 (∑' _ : Config N, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hf (fun x ↦ ?_)
      (Eventually.of_forall fun n x ↦ ?_)
    · simp only [Pi.sub_apply]
      simpa using ((tendsto_const_nhds (x := f x)).sub (testCut_limit ℓ f x)).pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _),Pi.sub_apply,testCut]
      split <;> simp [sq_nonneg]
  simpa using ht

theorem sign_error {h M : ℝ} {u : ℂ} (hm : ‖h‖ ≤ M) (hu : 0 ≤ h → u = 0) (v : ℂ) :
    -(h * ‖u‖^2) + 2 * (h * ‖v‖^2) ≤ 2*M * ‖u-v‖^2 := by
  rw [Real.norm_eq_abs,abs_le] at hm
  rcases le_total 0 h with hh|hh
  · rw [hu hh,norm_zero,zero_sub,norm_neg]
    nlinarith [mul_le_mul_of_nonneg_right hm.2 (sq_nonneg ‖v‖)]
  have he : ‖u‖ ≤ ‖u-v‖ + ‖v‖ := by simpa using norm_add_le (u-v) v
  have ha : ‖u‖ ^ 2 ≤ 2 * ‖u-v‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg (‖u-v‖ - ‖v‖)]
  have hs := neg_nonneg.mpr hh
  linear_combination (-h) * ha + 2 * mul_le_mul_of_nonneg_right hm.1 (sq_nonneg ‖u-v‖)

theorem kernel_sign (hℓ : 0 < ℓ) (hh : Continuous H) (he : ∀ X, H (-X) = H X)
    (hp : ∀ {F f}, Domain ℓ f → RealWave F f → 0 ≤ expect F H) (X : Torus N) : 0 ≤ H X := by
  let U : FieldFn N := fun Y ↦ ↑(min (H Y) 0)
  have hu : Continuous U := Complex.continuous_ofReal.comp (hh.min continuous_const)
  have hU : RealCoeffs U := ⟨hu.aestronglyMeasurable,
    ae_of_all _ fun Y ↦ by simp only [U,he,Complex.conj_ofReal]⟩
  have hw := hU.represent (hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  let u := realPart (fc U)
  have hq : Square u := hw.square
  obtain ⟨M,hm⟩ := isCompact_univ.bddAbove_image hh.norm.continuousOn
  let K (Y : Torus N) := -(H Y * ‖U Y‖^2)
  have hk : Continuous K := (hh.mul (hu.norm.pow _)).neg
  have hn (Y) (hy : 0 ≤ H Y) : U Y = 0 := by simp [U,min_eq_right hy]
  have ha : (∫ Y, K Y) ≤ 0 := by
    have ht := (hq.cut_error ℓ).const_mul (2*M)
    rw [mul_zero] at ht
    refine ge_of_tendsto' ht fun n ↦ ?_
    obtain ⟨V,hv⟩ := (testCut_domain hℓ n u).real_wave
    have hi : Integrable K volume := hk.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hj := expect_int hv.lp hh
    have hb := integral_mono (hi.add (hj.const_mul 2))
      ((normSq_int (hw.sub hv).lp).const_mul (2*M)) fun Y ↦
        sign_error (hm (Set.mem_image_of_mem _ (Set.mem_univ Y))) (hn Y) (V Y)
    simp only [Pi.add_apply] at hb
    rw [integral_add hi (hj.const_mul 2),integral_const_mul,integral_const_mul,
      ← normSq,(hw.sub hv).mass_eq] at hb
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (hp (testCut_domain hℓ n u) hv))).trans hb
  by_contra! h
  refine ha.not_gt (hk.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) ?_ (x := X) ?_)
  · intro Y
    change 0 ≤ -(H Y * ‖U Y‖^2)
    rcases le_total 0 (H Y) with hy|hy
    · simp [hn Y hy]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hy (sq_nonneg _))
  · simp [K,U,min_eq_left h.le,ne_of_lt h]

theorem sampledCharge_nn (hℓ : 0 < ℓ) (hf : Domain ℓ f) (i : Fin N) :
    0 ≤ sampledCharge ℓ i f := by
  refine ge_of_tendsto' (sampledCharge_limit hℓ hf i) fun n ↦ ?_
  exact sum_nonneg fun j _ ↦ edge_nn hℓ i j

theorem chargeValue_nn (hℓ : 0 < ℓ) (i : Fin N) (X : Torus N) :
    0 ≤ chargeValue ℓ i X := by
  refine kernel_sign hℓ (continuous_chargeValue hℓ i) ?_ ?_ X
  · intro Y
    simp only [chargeValue,edgeValue,character_inv,character_neg,Complex.conj_re]
  · intro G g hg hG
    rw [hG.charge_expect hℓ hg]
    exact sampledCharge_nn hℓ hg _

end CoulombBEC
