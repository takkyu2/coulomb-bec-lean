module

public import CoulombBEC.Quartic

/-!
# Removing the high momentum cutoff at fixed box and density
-/

@[expose] public section
noncomputable section
open Filter Topology Finset

namespace CoulombBEC

variable {ℓ u R : ℝ} {b : Box} {ψ : Amp b.N}

theorem envelope_high (ℓ : ℝ) (p : Wave) :
    1 / (energy ℓ p * peak ℓ p) ≤ 1 / (energy ℓ p) ^ 2 := by
  rcases (energy_nonneg ℓ p).eq_or_lt with ht|ht
  · simp [← ht]
  apply one_div_le_one_div_of_le (sq_pos_of_pos ht)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (peak_large ℓ p).le ht.le

theorem polar_sum (hℓ : 0 < ℓ) (hu : 0 < u) (hR : 0 < R) :
    (∑ p ∈ (polar hℓ hu R).modes, (polar hℓ hu R).fee ℓ p) - foldy ℓ 1 ≤
      ℓ ^ 3 * shellConstant * u + ℓ ^ 3 * shellConstant / R := by
  have h := ((polar hℓ hu R).fee_sum ℓ).sub (zeroPoint_sum hℓ).hasSum
  refine le_of_tendsto h (Eventually.of_forall fun s ↦ ?_)
  have hx := coulomb_low hℓ hu (s.filter fun k ↦ energy ℓ k < u ^ 2)
    (fun _ hk ↦ (mem_filter.mp hk).2)
  have hy := coulomb_high hℓ hR (s.filter fun k ↦ R ^ 2 ≤ energy ℓ k)
    (fun _ hk ↦ (mem_filter.mp hk).2)
  refine le_trans ?_ (add_le_add hx hy)
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  by_cases hk : k ∈ (polar hℓ hu R).modes
  · rw [polar_fee hk, sub_self]
    have := energy_nonneg ℓ k
    split_ifs <;> positivity
  have he := (envelope_fees ℓ k).1
  have hl := (neg_le_abs _).trans (he.trans (envelope_green ℓ k))
  have hh := (neg_le_abs _).trans (he.trans (envelope_high ℓ k))
  have hz : (polar hℓ hu R).fee ℓ k = 0 := by
    simp [Band.fee, Band.mean_off _ hk, Band.off _ _ hk]
  rw [hz, zero_sub]
  rw [mem_polar] at hk
  unfold green at hl
  by_cases h1 : energy ℓ k < u ^ 2
  · rw [ite_eq_left h1]
    exact hl.trans (le_add_of_nonneg_right (by split <;> positivity))
  rw [ite_eq_right h1, zero_add, ite_eq_left (le_of_not_gt (fun h2 ↦ hk ⟨le_of_not_gt h1, h2⟩))]
  exact hh

theorem trial_error (hℓ : 1 ≤ b.side) (m : ℕ) (R : ℝ) :
    let B := polar b.side_pos (dyadic_pos m) R
    ((2 * B.total + 1) / 2 * B.interactionCost b.side + B.remainder b.side) / b.N ≤
      b.volume * (trialCost m / b.density) := by
  intro B
  have hv : 1 ≤ b.volume := one_le_pow₀ hℓ
  have hn := b.num_pos
  have hs := shellConstant_pos
  have ha : (2 * B.total + 1) / 2 ≤ b.volume * ((2 * shellConstant + 1) / 2) := by
    have hh : B.total ≤ b.volume * shellConstant :=
      polar_total b.side_pos (dyadic_pos m) R
    linarith
  have hb : B.interactionCost b.side ≤ b.volume * shellConstant :=
    polar_cost b.side_pos (dyadic_pos m) R
  have hc : B.remainder b.side ≤ 8 * (2 * m + 1 : ℝ) * (b.volume * shellConstant) ^ 2 :=
    polar_remainder b.side_pos m R
  have hh := B.total_nonneg
  have hp := b.vol_pos
  refine (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2 * B.total + 1) / 2)) hc)
    hn.le).trans ?_
  refine (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right ha (mul_pos hp hs).le) le_rfl) hn.le).trans_eq ?_
  unfold Box.density trialCost
  field_simp

theorem foldy_upper (h : Ground b ψ) (hℓ : 1 ≤ b.side) (m : ℕ) :
    form b.side ψ ≤ foldy b.side 1 + b.volume * foldyError b.density m := by
  have ht : Tendsto (fun R : ℝ ↦ foldy b.side 1 + b.volume * foldyError b.density m +
      b.volume * shellConstant / R) atTop (𝓝 (foldy b.side 1 + b.volume * foldyError b.density m)) := by
    simpa using tendsto_const_nhds (x := foldy b.side 1 + b.volume * foldyError b.density m) |>.add
      ((tendsto_const_nhds (x := b.volume * shellConstant)).div_atTop tendsto_id)
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  let B := polar b.side_pos (dyadic_pos m) R
  refine (B.upper h).trans ?_
  have hx : (∑ p ∈ B.modes, B.fee b.side p) - foldy b.side 1 ≤
      b.volume * shellConstant * dyadic m + b.volume * shellConstant / R :=
    polar_sum b.side_pos (dyadic_pos m) hR
  have hy := trial_error hℓ m R
  dsimp only at hy
  unfold B at hx ⊢
  unfold foldyError
  linarith only [hx,hy]

end CoulombBEC
