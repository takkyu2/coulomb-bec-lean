module

public import CoulombBEC.Bilinear

/-!
# Small Coulomb rows at large resolvent parameter
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ a δ : ℝ}

def inverse (ℓ a : ℝ) (p : Wave) := 1 / (a + energy ℓ p)

theorem level_pos (ha : 1 ≤ a) (ℓ : ℝ) (x : Config N) : 0 < level ℓ a x :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le ha) (free_nonneg _ _)

theorem inverse_nonneg (ha : 1 ≤ a) (ℓ : ℝ) (p : Wave) : 0 ≤ inverse ℓ a p :=
  one_div_nonneg.mpr (add_nonneg (zero_le_one.trans ha) (energy_nonneg _ _))

theorem inverse_bound (ha : 1 ≤ a) (ℓ : ℝ) (p : Wave) :
    inverse ℓ a p ≤ weight ℓ p :=
  one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg one_pos (energy_nonneg _ _))
    (add_le_add_left ha _)

theorem inverse_sq_sum (ha : 1 ≤ a) (hℓ : 0 < ℓ) :
    Summable (fun p ↦ inverse ℓ a p ^ 2) := by
  refine summable_of_sum_le (fun p ↦ sq_nonneg _) fun s ↦ le_trans ?_ (weight_sq_sum hℓ s)
  exact sum_le_sum fun p _ ↦ pow_le_pow_left₀ (inverse_nonneg ha _ p) (inverse_bound ha _ p) 2

theorem inverse_sq_limit (hℓ : 0 < ℓ) :
    Tendsto (fun t : ℝ ↦ ∑' p, inverse ℓ t p ^ 2) atTop (𝓝 0) := by
  have hw : Summable (fun p ↦ weight ℓ p ^ 2) :=
    summable_of_sum_le (fun p ↦ sq_nonneg _) (weight_sq_sum hℓ)
  have ht (p : Wave) : Tendsto (fun t ↦ inverse ℓ t p ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have ht' := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (show Tendsto (fun t : ℝ ↦ t + energy ℓ p) atTop atTop from
        tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right (energy_nonneg _ _)) tendsto_id)
    simpa [inverse] using ht'.pow 2
  rw [← show ∑' _ : Wave, (0 : ℝ) = 0 by simp]
  refine tendsto_tsum_of_dominated_convergence hw ht ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht'
  intro p
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  exact pow_le_pow_left₀ (inverse_nonneg ht' _ p) (inverse_bound ht' _ p) 2

structure SmallRows (b : Box) (a δ : ℝ) : Prop where
  shift : 1 ≤ a
  scale : 0 < δ
  bound : δ * (∑' p, green b.side p ^ 2) +
    (∑' p, inverse b.side a p ^ 2) / δ ≤ 1 / b.N

theorem small_rows_exist (b : Box) : ∃ a δ, SmallRows b a δ := by
  let G := ∑' p, green b.side p ^ 2
  have hN := b.num_pos
  have hth : 0 < 1 / (2 * (b.N : ℝ)) := by positivity
  have ht : Tendsto (fun t : ℝ ↦ G / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨t, ht', hg⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds hth))).exists
  let δ := t⁻¹
  have hd : 0 < δ := inv_pos.mpr ht'
  have hw := (inverse_sq_limit b.side_pos).div_const δ
  rw [zero_div] at hw
  obtain ⟨a, ha, hi⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hw.eventually (gt_mem_nhds hth))).exists
  refine ⟨a, δ, ha, hd, ?_⟩
  change δ * G + _ ≤ _
  rw [show δ * G = G / t by unfold δ; ring]
  calc
    _ ≤ 1 / (2 * (b.N : ℝ)) + 1 / (2 * (b.N : ℝ)) := add_le_add (le_of_lt hg) (le_of_lt hi)
    _ = _ := by ring

def rowFee (ℓ a δ : ℝ) (q k : Wave) :=
  δ * green ℓ q ^ 2 + inverse ℓ a k ^ 2 / δ

variable {b : Box}

theorem SmallRows.fee_nonneg (h : SmallRows b a δ) (q k : Wave) :
    0 ≤ rowFee b.side a δ q k := add_nonneg (mul_nonneg h.scale.le (sq_nonneg _))
      (div_nonneg (sq_nonneg _) h.scale.le)

theorem SmallRows.fee (h : SmallRows b a δ) (s : Finset Wave)
    {σ : Wave → Wave} (hi : Function.Injective σ) :
    ∑ q ∈ s, rowFee b.side a δ q (σ q) ≤ 1 / b.N := by
  have h' := (inverse_sq_sum h.shift b.side_pos).sum_le_tsum (s.image σ)
    (fun _ _ ↦ sq_nonneg _)
  rw [sum_image hi.injOn] at h'
  unfold rowFee
  rw [sum_add_distrib, ← mul_sum, ← sum_div]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    ((green_square b.side_pos).1.sum_le_tsum s fun _ _ ↦ sq_nonneg _) h.scale.le)
    (div_le_div_of_nonneg_right h' h.scale.le)).trans h.bound

end CoulombBEC
