module

public import CoulombBEC.FieldMaximum

/-!
# Sampling density fluctuations at the particles without a volume loss
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P : ℝ} {c d : Wave → ℝ} {t : Finset Wave}

theorem fieldRate_pos (P : ℝ) : 0 < fieldRate P := by
  have := fieldConstant_pos
  unfold fieldRate
  positivity

theorem modeField_cost (b : Box) (ψ : Amp b.N) (c : Wave → ℝ) (t : Finset Wave) :
    sampleLoad b.side t (modeField c ψ) =
      ∑ p ∈ t, c p ^ 2 * mass (densityMode p ψ) / profileW b.side p := by
  simp only [sampleLoad,modeField,mass_scale]

theorem modeField_mono (hdc : ∀ p, |d p| ≤ |c p|) (t : Finset Wave) (b : Box) (ψ : Amp b.N) :
    sampleLoad b.side t (modeField d ψ) ≤ sampleLoad b.side t (modeField c ψ) := by
  rw [modeField_cost,modeField_cost]
  refine sum_le_sum fun p _ ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (mass_nonneg _)) (profileW_pos _ _).le
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdc p) 2

theorem Ground.max_field_grad (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P)
    (hdc : ∀ p, |d p| ≤ |c p|) (hz : ∀ a,
      fieldPower t (waveD b.side a d) ψ ≤ P^2 * fieldPower t d ψ) :
    (∑ i, shiftForm b.side (form b.side ψ) (taggedField t d ψ i) (taggedField t d ψ i)) ≤
    6 * P^2 * (fieldPower t d ψ + pairConstant P * (b.N:ℝ)^2 * ∑ p ∈ t, c p ^ 2) := by
  have hx (a : Fin 3) : pairPower t (waveD b.side a d) ψ ≤
      pairConstant P * (b.N:ℝ)^2 * (P^2 * ∑ p ∈ t, c p ^ 2) := by
    refine (h.pair_power hl hd ht _).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (pairConstant_pos P).le (sq_nonneg _)))
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have hu := (waveD_le ht hP d a hp).trans (mul_le_mul_of_nonneg_right (hdc p) hP.le)
    simpa only [sq_abs,mul_pow,mul_comm (c p ^ 2)] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  refine (h.field_grad t d).trans ((sum_le_sum (s := univ) fun a _ ↦
    add_le_add (mul_le_mul_of_nonneg_left (hz a) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (hx a) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_)
  simp
  ring

theorem Ground.field_bound (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (c : Wave → ℝ) :
    fieldPower t c ψ ≤ pairConstant P * (b.N:ℝ)^2 * (∑ p ∈ t, c p ^ 2) +
      16 * b.N * fieldRate P * sampleLoad b.side t (modeField c ψ) := by
  obtain ⟨d,hdc,hc,hz⟩ := field_max h.1 ht hP c
  have hg := h.max_field_grad hl hd ht hP hdc hz
  have hu := h.bottom.trace_dual hl hd (t := t) (u := modeField d ψ)
    (fun p _ ↦ (h.1.density p).scalar _) (h.1.tagged t d) (fieldRate P)
  change 2*fieldRate P * (∑ i, dot (taggedField t d ψ i) (taggedField t d ψ i)) ≤ _ at hu
  simp only [dot_self,sum_add_distrib,← mul_sum] at hu
  have hs := mul_le_mul_of_nonneg_left (modeField_mono hdc t b ψ)
    (by positivity : 0 ≤ 16*(b.N:ℝ)*fieldRate P^2)
  have hn : 0 ≤ fieldPower t d ψ := sum_nonneg fun _ _ ↦ mass_nonneg _
  have hp := mul_nonneg (mul_nonneg (pairConstant_pos P).le (sq_nonneg (b.N:ℝ)))
    (sum_nonneg (s := t) fun p _ ↦ sq_nonneg (c p))
  refine hc.trans ?_
  apply (mul_le_mul_iff_right₀ (fieldRate_pos P)).mp
  simp only [fieldRate,fieldPower] at hu hg hs hn ⊢
  have := fieldConstant_pos
  linear_combination hu + hg + hs + hn + (1+fieldConstant)*hp

end CoulombBEC
