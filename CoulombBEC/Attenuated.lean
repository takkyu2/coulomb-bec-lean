module

public import CoulombBEC.AveragedTrace
public import CoulombBEC.RowMass

/-!
# Comparison with a trace at the center of each translated kernel
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

variable {N : ℕ} {L ε : ℝ}

theorem attenuate_bound {n r : ℝ} (hn : 0 < n) (he : 0 < ε) (hr : 0 < r) (x y : ℂ) :
    attenuate ε n r * ‖x‖^2 ≤ ‖y‖^2 + n/ε * (‖x-y‖^2 / r) := by
  let a := ε*r/n
  have ha : 0 < a := by unfold a; positivity
  have hx := pow_le_pow_left₀ (norm_nonneg x) (norm_le_norm_sub_add x y) 2
  rw [show n/ε * (‖x-y‖^2 / r) = ‖x-y‖^2 / a by unfold a;field_simp,
    attenuate,one_div,inv_mul_eq_div,div_le_iff₀ (show 0 < 1+a by positivity)]
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [← mul_assoc, mul_add a (‖y‖^2), mul_div_cancel₀ _ ha.ne']
  nlinarith [mul_le_mul_of_nonneg_left hx ha.le,sq_nonneg (‖x-y‖ - a*‖y‖)]

theorem site_integrable {E : Type*} [NormedAddCommGroup E] {f : Site → E}
    (h : Continuous f) : Integrable f := h.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def screen (L ε : ℝ) (s : Finset (Fin N)) (z : Fin N → Site) (x : Site) :=
  ∑ j ∈ s, sampler L (x-z j) * attenuate ε N (sampleRow L s z j)

theorem screen_integral (hL : 0 < L)
    (s : Finset (Fin N)) (z : Fin N → Site) {F : Site → ℂ} (hc : Continuous F) (ε : ℝ) :
    (∫ x, screen L ε s z x * ‖F x‖^2) =
    ∫ r, sampler L r * ∑ j ∈ s, attenuate ε N (sampleRow L s z j) * ‖F (z j + r)‖^2 := by
  simp only [screen,sum_mul,mul_sum]
  rw [integral_finsetSum,integral_finsetSum]
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [← integral_add_left_eq_self _ (z j)]
    simp only [add_sub_cancel_left,mul_assoc]
  · intro j _
    exact site_integrable ((sampler_continuous hL).mul (continuous_const.mul
      ((hc.comp (continuous_const.add continuous_id)).norm.pow 2)))
  · intro j _
    exact site_integrable ((((sampler_continuous hL).comp
      (continuous_id.sub continuous_const)).mul continuous_const).mul (hc.norm.pow 2))

theorem screened_trace (hL : 0 < L) (hn : 0 < (N:ℝ)) (he : 0 < ε)
    (s : Finset (Fin N)) (z : Fin N → Site) (t : Finset Wave) (u : Wave → ℂ) :
    (∫ x, screen L ε s z x * ‖wavePoly t u x‖^2) ≤
    (∑ j ∈ s, ‖wavePoly t u (z j)‖^2) + (N:ℝ)/ε * waveBudget L t u := by
  let F := wavePoly t u
  let A (r : Site) := ∑ j ∈ s, ‖F (z j + r) - F (z j)‖^2 / sampleRow L s z j
  let M := ∑ j ∈ s, ‖F (z j)‖^2
  let B (r : Site) := ∑ j ∈ s, attenuate ε N (sampleRow L s z j) * ‖F (z j + r)‖^2
  have hc : Continuous F := wave_continuous t u
  have hb : Continuous B := continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((hc.comp (continuous_const.add continuous_id)).norm.pow 2)
  have ha : Continuous A := continuous_finsetSum _ fun j _ ↦
    ((((hc.comp (continuous_const.add continuous_id)).sub continuous_const).norm.pow 2).div_const _)
  have hu (r : Site) : B r ≤ M + N / ε * A r := by
    unfold M A
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j hj ↦ attenuate_bound hn he (sampleRow_pos hL hj z) _ _
  rw [screen_integral hL s z hc]
  have hi : Integrable (fun r ↦ sampler L r * M) := (sampler_integrable hL).mul_const M
  have hj : Integrable (fun r ↦ sampler L r * A r) := site_integrable ((sampler_continuous hL).mul ha)
  calc
    _ ≤ ∫ r, (sampler L r * M + (N:ℝ)/ε * (sampler L r * A r)) := by
      refine integral_mono (site_integrable ((sampler_continuous hL).mul hb))
        (hi.add (hj.const_mul _)) fun r ↦ ?_
      exact (mul_le_mul_of_nonneg_left (hu r) (sampler_nn hL r)).trans_eq (by ring)
    _ ≤ _ := by
      rw [integral_add hi (hj.const_mul _),integral_mul_const,sampler_mass hL,one_mul,
        integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_sample_diff hL t u s z)
        (by positivity))

end CoulombBEC
