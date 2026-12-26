module

public import CoulombBEC.GridEndpoint

/-!
# Total variation bound for normalized squared wavefunctions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators
variable {N : ℕ} {F G : FieldFn N} {δ C : ℝ}

theorem sq_difference (hδ : 0 < δ) (a b : ℂ) :
    |‖a‖^2 - ‖b‖^2| ≤ δ * (‖a‖^2 + ‖b‖^2) + δ⁻¹ * ‖a-b‖^2 := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
  refine (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b)
    (add_nonneg (norm_nonneg a) (norm_nonneg b))).trans ?_
  apply le_of_mul_le_mul_left _ hδ
  rw [mul_add δ (_*_) (δ⁻¹ * _),← mul_assoc δ δ⁻¹, mul_inv_cancel₀ hδ.ne']
  nlinarith only [sq_nonneg (δ*‖a‖-‖a-b‖/2),sq_nonneg (δ*‖b‖-‖a-b‖/2),
    sq_nonneg ‖a-b‖]

theorem density_variation (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (hF : normSq F = 1) (hG : normSq G = 1)
    (hδ : 0 < δ) (h : waveSize (F-G) ≤ δ) :
    (∫ X, |‖F X‖^2 - ‖G X‖^2|) ≤ 3*δ := by
  have hi := normSq_int hf
  have hj := normSq_int hg
  have hk := normSq_int (hf.sub hg)
  have ha := integral_mono (hi.sub hj).abs
    (((hi.add hj).const_mul δ).add (hk.const_mul δ⁻¹))
    (fun X ↦ sq_difference hδ (F X) (G X))
  simp only [Pi.add_apply,Pi.sub_apply] at ha
  erw [integral_add ((hi.add hj).const_mul δ) (hk.const_mul δ⁻¹),integral_const_mul,
    integral_add hi hj,integral_const_mul] at ha
  change _ ≤ δ * (normSq F + normSq G) + δ⁻¹ * normSq (F-G) at ha
  rw [hF,hG,← waveSize_sq] at ha
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (waveSize_nn _) h 2) (inv_pos.mpr hδ).le
  rw [sq δ,← mul_assoc δ⁻¹ δ δ,inv_mul_cancel₀ hδ.ne'] at hu
  linarith only [ha,hu]

variable {m : ℕ+} {u : Sites N m → ℝ}

def EndpointNear (u : Sites N m → ℝ) (F : FieldFn N) (δ : ℝ) :=
  ∀ (H : Sites N m → ℝ) (C : ℝ), 0 ≤ C → (∀ x, |H x| ≤ C) →
    |(𝔼 x, u x^2 * H x) - expect F (fun X ↦ H (meshLabels m.val X))| ≤ 3*δ*C

theorem rounded_int (hf : MemLp F 2 volume) (H : Sites N m → ℝ) :
    Integrable (fun X ↦ H (meshLabels m.val X) * ‖F X‖^2) := by
  obtain ⟨K,hk⟩ := (Set.finite_range (fun x ↦ ‖H x‖)).bddAbove
  exact Integrable.bdd_mul (c:=K) (normSq_int hf) ((configuration_mesh m.val N).int H).1
    (ae_of_all _ fun X ↦ hk ⟨_,rfl⟩)

theorem endpoint_near (hf : MemLp F 2 volume) (hF : normSq F = 1)
    (hu : rms u = 1) (hδ : 0 < δ) (h : waveSize (meshLift u - F) ≤ δ) :
    EndpointNear u F δ := by
  have hn : normSq (meshLift u) = 1 := by rw [← waveSize_sq,meshLift_size,hu,one_pow]
  have hv := density_variation (meshLift_lp u) hf hn hF hδ h
  intro H C hc hC
  have he : (𝔼 x, u x^2 * H x) = expect (meshLift u) (fun X ↦ H (meshLabels m.val X)) := by
    rw [← (configuration_mesh m.val N).mean]
    apply integral_congr_ae
    filter_upwards with X
    simp only [meshLift,stepLift,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
  have hi := rounded_int (meshLift_lp u) H
  have hj := rounded_int hf H
  rw [he,expect,expect,← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  have hk := ((normSq_int (meshLift_lp u)).sub (normSq_int hf)).abs
  refine (integral_mono (hi.sub hj).abs (hk.mul_const C) ?_).trans ?_
  · intro X
    simp only [Pi.sub_apply]
    rw [← mul_sub,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hv hc

end CoulombBEC
