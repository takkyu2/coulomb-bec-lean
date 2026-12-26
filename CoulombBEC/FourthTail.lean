module

public import CoulombBEC.ShortIncidence
public import CoulombBEC.FlatMetric

/-!
# Integrable majorant with an inverse fourth power tail on the whole torus
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {ℓ δ : ℝ}

def fourthTail (ℓ δ : ℝ) (z : Site) := annKernel ℓ δ (ℓ/4) z ^ 2 + (4/ℓ)^4

def spectatorKernel (ℓ δ : ℝ) (z : Site) :=
  ballKernel ℓ δ 0 z + δ^2 * fourthTail ℓ δ z

theorem fourthTail_nn (ℓ δ : ℝ) (z : Site) : 0 ≤ fourthTail ℓ δ z := by
  unfold fourthTail
  positivity

theorem spectatorKernel_nn (ℓ δ : ℝ) (z : Site) : 0 ≤ spectatorKernel ℓ δ z :=
  add_nonneg (ballKernel_nn _ _ _ _) (mul_nonneg (sq_nonneg _) (fourthTail_nn _ _ _))

theorem fourthTail_dom (hl : 0 < ℓ) (hd : 0 < δ) {z : Site} (hz : δ < siteRadius ℓ z) :
    (siteRadius ℓ z ^ 4)⁻¹ ≤ fourthTail ℓ δ z := by
  unfold fourthTail
  by_cases hh : siteRadius ℓ z ≤ ℓ/4
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [annKernel_sq,annPower,Set.indicator_of_mem (show siteRadius ℓ z ∈ Set.Ioc δ (ℓ/4)
      from ⟨hz,hh⟩)]
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  rw [← inv_pow]
  apply pow_le_pow_left₀ (inv_nonneg.mpr (hd.trans hz).le)
  rw [inv_le_iff_one_le_mul₀ (hd.trans hz),div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith

theorem fourthTail_integral (hl : 0 < ℓ) (hd : 0 < δ) (hs : δ < ℓ/4) :
    Integrable (fourthTail ℓ δ) volume ∧
      (∫ z, fourthTail ℓ δ z) ≤ (4*π+64) / (ℓ^3 * δ) := by
  have hh := annKernel_second hl hd hs (by linarith)
  have hi := Integrable.of_integral_ne_zero (hh.trans_ne (by
    have hp := sub_pos.mpr (one_div_lt_one_div_of_lt hd hs)
    simp only [one_div] at hp
    positivity))
  refine ⟨hi.add (integrable_const _),?_⟩
  unfold fourthTail
  rw [integral_add hi (integrable_const _),hh,integral_const,probReal_univ,one_smul]
  rw [add_div]
  apply add_le_add
  · rw [div_mul_eq_div_div,div_eq_mul_inv _ δ]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  · field_simp
    linarith

theorem spectatorKernel_integral (hl : 0 < ℓ) (hd : 0 < δ) (hs : δ < ℓ/4) :
    Integrable (spectatorKernel ℓ δ) volume ∧
      (∫ z, spectatorKernel ℓ δ z) ≤ (8*π+64) * δ / ℓ^3 := by
  have hb := ballKernel_int hl hd (by linarith : δ < ℓ/2) 0
  obtain ⟨hi,he⟩ := fourthTail_integral hl hd hs
  refine ⟨hb.add (hi.const_mul _),?_⟩
  unfold spectatorKernel
  rw [integral_add hb (hi.const_mul _),integral_const_mul,
    ballKernel_integral hl hd (by linarith),ballMass]
  push_cast
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sq_nonneg δ))).trans_eq ?_
  field_simp
  ring

end CoulombBEC
