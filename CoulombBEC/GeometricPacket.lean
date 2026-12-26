module

public import CoulombBEC.Definitions

/-!
# A truncated geometric packet with uniformly bounded logarithmic derivative
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {m : ℕ}

def packetRatio (m : ℕ) := (m:ℝ)/(m+1)
def packetNorm (m : ℕ) := ∑ k ∈ range m, packetRatio m ^ k
def packetCoeff (m : ℕ) (k : Fin m) := packetRatio m ^ k.val / packetNorm m

theorem ratio_nneg (m : ℕ) : 0 ≤ packetRatio m := by unfold packetRatio; positivity

theorem ratio_le (m : ℕ) : packetRatio m ≤ 1 := by
  rw [packetRatio,div_le_one (by positivity)]
  linarith

theorem ratio_pow (hm : 0 < m) : packetRatio m ^ m ≤ 1/2 := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have hi := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/m by
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) m
  rw [show 1 + (m:ℝ)*(1/m) = 2 by field_simp; ring] at hi
  rw [show packetRatio m = (1 + 1/(m:ℝ))⁻¹ by unfold packetRatio; field_simp,inv_pow,one_div (2:ℝ)]
  exact inv_anti₀ (by norm_num) hi

theorem packetNorm_lower (hm : 0 < m) : (m:ℝ)/2 ≤ packetNorm m := by
  have he := geom_sum_mul (packetRatio m) m
  rw [show packetRatio m - 1 = -1/((m:ℝ)+1) by unfold packetRatio; field_simp; ring,
    ← packetNorm] at he
  have ht := mul_le_mul_of_nonneg_right (ratio_pow hm) (show 0 ≤ (m:ℝ)+1 by positivity)
  field_simp at he
  linarith

theorem packetNorm_pos (hm : 0 < m) : 0 < packetNorm m :=
  lt_of_lt_of_le (by positivity) (packetNorm_lower hm)

theorem packetCoeff_total (hm : 0 < m) : ∑ k, packetCoeff m k = 1 := by
  rw [show (∑ k, packetCoeff m k) = packetNorm m / packetNorm m by
    simp only [packetCoeff,← sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ packetRatio m ^ i),packetNorm]]
  exact div_self (packetNorm_pos hm).ne'

theorem packetCoeff_bound (hm : 0 < m) (k : Fin m) :
    0 ≤ packetCoeff m k ∧ packetCoeff m k ≤ 2/m := by
  have hr := ratio_nneg m
  have hn := packetNorm_pos hm
  unfold packetCoeff
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ hn (by positivity)]
  linarith only [packetNorm_lower hm, mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) m)
    (pow_le_one₀ hr (ratio_le m) (n := k.val))]

theorem geom_first_identity (z : ℂ) (m : ℕ) :
    (1-z) * ∑ k ∈ range m, (k:ℂ)*z^k =
    z * (∑ k ∈ range m, z^k) - m*z^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,ih,Nat.cast_succ,pow_succ]
    ring

theorem geom_first_bound (hm : 0 < m) {z : ℂ} (hz : ‖z‖ = packetRatio m) :
    ‖∑ k ∈ range m, (k:ℂ)*z^k‖ ≤ 3*m * ‖∑ k ∈ range m, z^k‖ := by
  have hn : 1 ≤ ((m:ℝ)+1)*‖1-z‖ := by
    have he := norm_sub_norm_le (1:ℂ) z
    rw [norm_one,hz,packetRatio] at he
    field_simp at he
    linarith
  have hp : 0 < ‖1-z‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hn) (by positivity)
  have hu : ‖z^m‖ ≤ ‖1-z‖ * ‖∑ k ∈ range m, z^k‖ := by
    rw [← norm_mul,← neg_sub z 1,neg_mul,mul_geom_sum,norm_neg]
    have hu := norm_sub_norm_le (1:ℂ) (z^m)
    rw [norm_one,norm_sub_rev] at hu
    linarith only [hu,show ‖z^m‖ ≤ 1/2 by rw [norm_pow,hz]; exact ratio_pow hm]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← norm_mul,geom_first_identity]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,hz,Complex.norm_natCast]
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he := mul_le_of_le_one_left (norm_nonneg (∑ k ∈ range m, z^k)) (ratio_le m)
  linear_combination he + (m:ℝ)*hu + ‖∑ k ∈ range m, z^k‖*hn +
    (‖1-z‖ * ‖∑ k ∈ range m, z^k‖)*hm1

theorem packetCoeff_deriv (hm : 0 < m) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ k : Fin m, (k.val:ℂ) * ((packetCoeff m k:ℂ) * z^k.val)‖ ≤
      3*m * ‖∑ k : Fin m, (packetCoeff m k:ℂ) * z^k.val‖ := by
  let d := (packetRatio m:ℂ)*z
  have hd : ‖d‖ = packetRatio m := by
    simp [d,hz,abs_of_nonneg (ratio_nneg m)]
  have he (k : Fin m) : (packetCoeff m k:ℂ) * z^k.val = d^k.val / packetNorm m := by
    simp only [packetCoeff,d,Complex.ofReal_div,Complex.ofReal_pow,mul_pow]
    ring
  simp only [he,← mul_div_assoc,← sum_div,norm_div]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i:ℂ)*d^i),
    Fin.sum_univ_eq_sum_range (fun i ↦ d^i)]
  exact div_le_div_of_nonneg_right (geom_first_bound hm hd) (norm_nonneg _)

end CoulombBEC
