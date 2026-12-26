module

public import CoulombBEC.Schur

/-!
# Point charges on the full form domain

First the absolutely convergent form, then a quantitative, state-uniform UV
estimate. The fixed-box heat regularization is removed separately.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ K : ℝ} {ψ φ : Amp N} {v : Wave → ℝ}

/-- The cutoff uses |p| < K². -/
def retained (hℓ : 0 < ℓ) (K : ℝ) : Finset Wave :=
  ((energy_sublevel_finite hℓ ((K ^ 2) ^ 2)).subset
    (show {q | energy ℓ q < (K ^ 2) ^ 2} ⊆ _ from fun q h ↦ (show energy ℓ q < (K ^ 2) ^ 2 from h).le)).toFinset

@[simp] theorem mem_retained (hℓ : 0 < ℓ) (K : ℝ) (q : Wave) :
    q ∈ retained hℓ K ↔ energy ℓ q < (K ^ 2) ^ 2 := by simp [retained]

def cutInteraction (hℓ : 0 < ℓ) (K : ℝ) (v : Wave → ℝ) (ψ φ : Amp N) :=
  (∑ p ∈ retained hℓ K, v p * pairs ψ φ p) / (4 * (N : ℝ))

def cost (ℓ : ℝ) (ψ : Amp N) := N * mass ψ + kinetic ℓ ψ

theorem cost_nonneg (ℓ : ℝ) (ψ : Amp N) : 0 ≤ cost ℓ ψ :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mass_nonneg _)) (kinetic_nonneg _ _)

theorem bounded_tail (hℓ : 0 < ℓ) (hK : 0 < K) (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ)
    (hv : ∀ p, |v p| ≤ green ℓ p) (s : Finset Wave) (hs : ∀ p ∈ s, p ∉ retained hℓ K) :
    ∑ p ∈ s, |v p * pairs ψ φ p| ≤
      N * (rowConstant ℓ / K) * (cost ℓ ψ + cost ℓ φ) / 2 := by
  have hh := pairs_high hℓ hK hψ hφ s (fun p hp ↦
    le_of_not_gt fun he ↦ hs p hp ((mem_retained _ _ _).mpr he))
  refine le_trans (b := ∑ p ∈ s, |green ℓ p * pairs ψ φ p|) (sum_le_sum fun p _ ↦ ?_) ?_
  · rw [abs_mul, abs_mul, abs_of_nonneg (green_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (hv p) (abs_nonneg _)
  unfold cost
  linarith

theorem interaction_summable (hℓ : 0 < ℓ) (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ)
    (hv : ∀ p, |v p| ≤ green ℓ p) :
    Summable fun p ↦ v p * pairs ψ φ p := by
  let S := retained hℓ 1
  let t := fun p ↦ |v p * pairs ψ φ p|
  refine Summable.of_abs (summable_of_sum_le (fun _ ↦ abs_nonneg _)
    (c := (∑ p ∈ S, t p) + N * (rowConstant ℓ / 1) * (cost ℓ ψ + cost ℓ φ) / 2) ?_)
  intro s
  have h0 : S ⊆ s ∪ S := subset_union_right
  have hs : s ⊆ s ∪ S := subset_union_left
  apply (sum_le_sum_of_subset_of_nonneg (f := t) hs (fun p _ _ ↦ abs_nonneg _)).trans
  rw [← sum_sdiff h0, add_comm]
  exact add_le_add le_rfl (bounded_tail hℓ one_pos hψ hφ hv _ fun p hp ↦ (mem_sdiff.mp hp).2)

theorem abs_green_le (ℓ : ℝ) (p : Wave) : |green ℓ p| ≤ green ℓ p :=
  (abs_of_nonneg (green_nonneg _ _)).le

theorem point_form (hℓ : 0 < ℓ) (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ) :
    Summable (fun p ↦ |green ℓ p * pairs ψ φ p|) :=
  (interaction_summable hℓ hψ hφ (abs_green_le ℓ)).abs

/-- Quantitative uniformity on sets of bounded form norm, at fixed volume. -/
theorem point_tail (hℓ : 0 < ℓ) (hN : 0 < (N : ℝ)) (hK : 0 < K)
    (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ) (hv : ∀ p, |v p| ≤ green ℓ p) :
    |interaction v ψ φ - cutInteraction hℓ K v ψ φ| ≤
      rowConstant ℓ / (8 * K) * (cost ℓ ψ + cost ℓ φ) := by
  have ht := interaction_summable hℓ hψ hφ hv
  let f := fun p ↦ v p * pairs ψ φ p
  have hab : |(∑' p, f p) - ∑ p ∈ retained hℓ K, f p| ≤
      N * (rowConstant ℓ / K) * (cost ℓ ψ + cost ℓ φ) / 2 := by
    refine le_of_tendsto ((ht.hasSum.sub_const (∑ p ∈ retained hℓ K, f p)).abs) ?_
    filter_upwards [eventually_ge_atTop (retained hℓ K)] with s hs
    change |∑ p ∈ s, f p - ∑ p ∈ retained hℓ K, f p| ≤ _
    rw [← sum_sdiff_eq_sub hs]
    exact (abs_sum_le_sum_abs _ _).trans (bounded_tail hℓ hK hψ hφ hv _ fun _ hp ↦
      (mem_sdiff.mp hp).2)
  rw [interaction, cutInteraction, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 4 * (N : ℝ))]
  exact (div_le_div_of_nonneg_right hab (by positivity)).trans_eq (by field_simp; ring)

theorem point_cutoff_limit (hℓ : 0 < ℓ) (hN : 0 < (N : ℝ)) (hψ : Domain ℓ ψ)
    (hφ : Domain ℓ φ) (hv : ∀ p, |v p| ≤ green ℓ p) :
    Tendsto (fun K ↦ cutInteraction hℓ K v ψ φ) atTop (𝓝 (interaction v ψ φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun K : ℝ ↦ rowConstant ℓ / (8 * K) * (cost ℓ ψ + cost ℓ φ))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := rowConstant ℓ)).div_atTop
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8))).mul_const (cost ℓ ψ + cost ℓ φ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact point_tail hℓ hN hK hψ hφ hv

theorem smooth_le (ℓ : ℝ) {s : ℝ} (hs : 0 ≤ s) (p : Wave) :
    |smoothGreen ℓ s p| ≤ green ℓ p := by
  rw [smoothGreen, abs_mul, abs_of_nonneg (green_nonneg _ _), abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (green_nonneg _ _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (energy_nonneg _ _)))

theorem smooth_tendsto (ℓ : ℝ) (p : Wave) :
    Tendsto (fun s ↦ smoothGreen ℓ s p) (𝓝[≥] 0) (𝓝 (green ℓ p)) := by
  have h : Continuous (fun s ↦ smoothGreen ℓ s p) := by unfold smoothGreen; fun_prop
  simpa [smoothGreen] using h.continuousWithinAt (x := 0) (s := Set.Ici 0) |>.tendsto

/-- Fixed-box removal of heat smearing on the actual H¹ form domain. -/
theorem point_heat_limit (hℓ : 0 < ℓ) (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ) :
    Tendsto (fun s ↦ interaction (smoothGreen ℓ s) ψ φ) (𝓝[≥] 0)
      (𝓝 (interaction (green ℓ) ψ φ)) := by
  unfold interaction
  refine Tendsto.div_const (tendsto_tsum_of_dominated_convergence
    (point_form hℓ hψ hφ) (fun p ↦ (smooth_tendsto ℓ p).mul_const (pairs ψ φ p)) ?_) _
  filter_upwards [self_mem_nhdsWithin] with s hs
  intro p
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (green_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (smooth_le ℓ hs p) (abs_nonneg _)

end CoulombBEC
