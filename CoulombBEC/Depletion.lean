module

public import CoulombBEC.Remainder
public import CoulombBEC.Infrared

/-!
# From the total energy discrepancy to the infrared number and depletion
-/

@[expose] public section
noncomputable section
open Filter Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {u K X : ℝ}

def depleted (b : Box) (ψ : Amp b.N) := b.density * (1 - qZero ψ)

theorem Ground.depleted_nonneg (h : Ground b ψ) : 0 ≤ depleted b ψ :=
  mul_nonneg b.density_pos.le (sub_nonneg.mpr (qZero_bounds b.num_pos h.1 h.2.2.1).2)

theorem Ground.depleted_sum (h : Ground b ψ) : HasSum (outside ψ) (b.volume * depleted b ψ) := by
  convert excitation_number b.num_pos h.1 h.2.2.1 using 1
  rw [depleted,b.number]
  ring

theorem green_side (b : Box) (p : Wave) : green b.side p ≤ b.side ^ 2 := by
  by_cases hp : p = 0
  · simp [hp, sq_nonneg]
  have hh : 1 / b.side ≤ mesh b.side := by
    rw [mesh]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) b.side_pos.le
  have ht : 1 / b.side ^ 2 ≤ energy b.side p := by
    rw [← one_pow 2, ← div_pow]
    exact pow_le_pow_left₀ (one_div_nonneg.mpr b.side_pos.le)
      (hh.trans (mesh_le_norm (mesh_pos b.side_pos) hp)) _
  exact (one_div_le_one_div_of_le (one_div_pos.mpr (sq_pos_of_pos b.side_pos)) ht).trans_eq
    (one_div_one_div _)

theorem infrared_count (h : Ground b ψ) (hu : 0 < u)
    (hX : (∑' p, |balance b ψ p|) ≤ b.volume * X) :
    Low (energy b.side) (outside ψ) (u ^ 2) (b.volume * (shellConstant * u + b.side ^ 2 * X)) := by
  intro s hs
  have ha := coulomb_low b.side_pos hu s hs
  have hb := (((balance_sum h).summable.abs).sum_le_tsum s (fun _ _ ↦ abs_nonneg _)).trans hX
  refine le_trans ?_ ((add_le_add ha (mul_le_mul_of_nonneg_left hb (sq_nonneg b.side))).trans_eq ?_)
  · rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ ↦ ?_
    change outside ψ p ≤ green b.side p + b.side ^ 2 * |balance b ψ p|
    have hh := mul_le_mul_of_nonneg_left (balance_ir b ψ p) (green_nonneg b.side p)
    rw [← mul_assoc, mul_comm (green b.side p), green_poisson b.side_pos] at hh
    by_cases hp : p = 0
    · simp [hp]
    rw [ite_eq_right hp, sub_zero, one_mul] at hh
    refine hh.trans ?_
    have hm : max 0 (balance b ψ p) ≤ |balance b ψ p| := max_le (abs_nonneg _) (le_abs_self _)
    have hn := mul_le_mul (green_side b p) hm (le_max_left _ _) (sq_nonneg _)
    linarith only [hn, green_nonneg b.side p]
  unfold Box.volume
  ring

theorem total_from_ir (h : Ground b ψ) (hd : 1 ≤ b.density)
    (hX : (∑' p, |balance b ψ p|) ≤ b.volume * X) :
    depleted b ψ ≤ shellConstant + staticConstant / 4 + b.side ^ 2 * X := by
  apply (mul_le_mul_iff_right₀ b.vol_pos).mp
  refine le_of_tendsto h.depleted_sum (Eventually.of_forall fun s ↦ ?_)
  rw [← sum_filter_add_sum_filter_not s (fun p ↦ energy b.side p < 1 ^ 2)]
  have hl := infrared_count h one_pos hX (s.filter fun p ↦ energy b.side p < 1 ^ 2)
    (fun _ hp ↦ (mem_filter.mp hp).2)
  have hr : (∑ p ∈ s.filter (fun p ↦ ¬energy b.side p < 1 ^ 2), outside ψ p) ≤
      kinetic b.side ψ := by
    rw [← h.1.outside_kinetic.tsum_eq]
    refine le_trans ?_ (h.1.outside_kinetic.summable.sum_le_tsum (s.filter fun p ↦ ¬energy b.side p < 1 ^ 2)
      (fun _ _ ↦ mul_nonneg (energy_nonneg _ _) (outside_nonneg _ _)))
    refine sum_le_sum fun p hp ↦ ?_
    exact le_mul_of_one_le_left (outside_nonneg _ _)
      (by simpa using le_of_not_gt (mem_filter.mp hp).2)
  exact (add_le_add hl (hr.trans (uniform_kinetic h hd))).trans_eq (by ring)

theorem weighted_count (h : Ground b ψ) (hX : (∑' p, |balance b ψ p|) ≤ b.volume * X)
    (hK : (∑' p, |excess b ψ p|) / b.volume ≤ K) (s : Finset Wave) :
    ∑ p ∈ s, energy b.side p * |outside ψ p - reference b.side p| ≤
      b.volume * (X + K / 4) := by
  rw [div_le_iff₀' b.vol_pos] at hK
  have ha := ((balance_sum h).summable.abs.sum_le_tsum s (fun _ _ ↦ abs_nonneg _)).trans hX
  have hb := ((excess_sum h).summable.abs.sum_le_tsum s (fun _ _ ↦ abs_nonneg _)).trans hK
  refine le_trans ?_ ((add_le_add ha (div_le_div_of_nonneg_right hb (by norm_num :
    (0:ℝ) ≤ 4))).trans_eq (by ring))
  rw [sum_div, ← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have hh := abs_sub (balance b ψ p) (excess b ψ p / 4)
  rw [balance, add_sub_cancel_right, abs_mul, abs_of_nonneg (energy_nonneg _ _), abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 4)] at hh
  exact hh

theorem depletion_transfer (h : Ground b ψ) (hu : 0 < u)
    (hX : (∑' p, |balance b ψ p|) ≤ b.volume * X)
    (hK : (∑' p, |excess b ψ p|) / b.volume ≤ K) :
    |depleted b ψ - boxSum b.side| ≤
      shellConstant * u + b.side ^ 2 * X + shellConstant * u + (X + K / 4) / u ^ 2 ∧
    ∀ s : Finset Wave, ∑ p ∈ s, (1 + energy b.side p) * |outside ψ p - reference b.side p| ≤
      b.volume * (shellConstant * u + b.side ^ 2 * X + shellConstant * u +
        (X + K / 4) / u ^ 2 + (X + K / 4)) :=
  infrared_depletion (outside_nonneg ψ) (reference_nonneg b.side) (energy_nonneg b.side)
    (sq_pos_of_pos hu) b.vol_pos b.number (excitation_number b.num_pos h.1 h.2.2.1)
    (reference_hasSum b.side_pos) (infrared_count h hu hX) (reference_low b.side_pos hu)
    (weighted_count h hX hK)

end CoulombBEC
