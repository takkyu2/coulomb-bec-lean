module

public import CoulombBEC.Lattice

/-!
# Uniform Coulomb sums

Rescaling the side by the chosen radius reduces both estimates to the same
integrable envelope. The mesh can be larger than the cutoff.
-/

@[expose] public section
noncomputable section
open Real Finset Filter Topology

namespace CoulombBEC

theorem shellConstant_pos : 0 < shellConstant := mul_pos (by norm_num) depletionConstant_pos

variable {ℓ u : ℝ}

theorem energy_nonneg (ℓ : ℝ) (k : Wave) : 0 ≤ energy ℓ k := sq_nonneg _

theorem radius_nonneg (ℓ : ℝ) (k : Wave) : 0 ≤ radius ℓ k := norm_nonneg _

theorem radius_scale (hu : 0 < u) (ℓ : ℝ) (k : Wave) :
    radius (ℓ * u) k = radius ℓ k / u := by
  have h : point (mesh (ℓ * u)) k = u⁻¹ • point (mesh ℓ) k := by
    ext i
    simp [mesh, div_eq_mul_inv]
    ring
  rw [radius, h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), radius,
    div_eq_mul_inv, mul_comm]

theorem envelope_dom : ∀ t, |envelope t| ≤ envelope t :=
  fun t ↦ le_of_eq (abs_of_nonneg (envelope_nonneg t))

theorem shell_sum (hℓ : 0 < ℓ) (hu : 0 < u) (s : Finset Wave) :
    ∑ k ∈ s, 2 * envelope (radius ℓ k / u) ≤ ℓ ^ 3 * shellConstant * u ^ 3 := by
  have hl := mul_pos hℓ hu
  have hb := uniform_profile hl envelope_dom
  rw [div_le_iff₀ (by positivity : 0 < (ℓ * u) ^ 3)] at hb
  simp_rw [← radius_scale hu]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (((profile_hasSum hl envelope_dom).summable.sum_le_tsum
    s (fun _ _ ↦ envelope_nonneg _)).trans hb) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  unfold shellConstant
  ring

private theorem infrared_single (hu : 0 < u) {r : ℝ} (hr : r ^ 2 < u ^ 2) :
    u ^ 2 * (1 / r ^ 2) ≤ 2 * envelope (r / u) := by
  by_cases h : r = 0
  · simp [h]
  have hp := plasma_pos (r / u)
  have hb : plasma (r / u) ≤ 2 := by
    have h1 : (r / u) ^ 2 < 1 := by rw [div_pow, div_lt_one (by positivity)]; exact hr
    nlinarith [plasma_sq (r / u), sq_nonneg (r / u)]
  unfold envelope
  rw [div_pow]
  have hsq := sq_pos_of_ne_zero h
  field_simp
  exact div_le_div_of_nonneg_right hb hsq.le

private theorem ultraviolet_single (hu : 0 < u) {r : ℝ} (hr : u ^ 2 ≤ r ^ 2) :
    u ^ 4 * (1 / (r ^ 2) ^ 2) ≤ 2 * envelope (r / u) := by
  have hsq : 0 < r ^ 2 := (sq_pos_of_pos hu).trans_le hr
  have h : r ≠ 0 := by rintro rfl; norm_num at hsq
  have hp := plasma_pos (r / u)
  have hb : plasma (r / u) ≤ 2 * (r / u) ^ 2 := by
    have h1 : 1 ≤ (r / u) ^ 2 := by rw [div_pow, one_le_div (by positivity)]; exact hr
    nlinarith [plasma_sq (r / u), sq_nonneg ((r / u) ^ 2 - 1)]
  have hb' : plasma (r / u) * u ^ 2 ≤ 2 * r ^ 2 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hb
    exact hb
  unfold envelope
  rw [div_pow]
  field_simp
  rw [div_le_div_iff₀ (by positivity : 0 < r ^ 4) hsq]
  nlinarith [mul_le_mul_of_nonneg_right hb' hsq.le]

/-- Uniform infrared bound, with the inverse at zero interpreted as zero. -/
theorem coulomb_low (hℓ : 0 < ℓ) (hu : 0 < u) :
    Low (energy ℓ) (fun k ↦ 1 / energy ℓ k) (u ^ 2) (ℓ ^ 3 * shellConstant * u) := by
  intro s hs
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hu)).mp
  rw [mul_sum]
  refine ((sum_le_sum fun k hk ↦ infrared_single hu (hs k hk)).trans
    (shell_sum hℓ hu s)).trans_eq ?_
  ring

theorem coulomb_high (hℓ : 0 < ℓ) (hu : 0 < u) (s : Finset Wave)
    (hs : ∀ k ∈ s, u ^ 2 ≤ energy ℓ k) :
    ∑ k ∈ s, 1 / (energy ℓ k) ^ 2 ≤ ℓ ^ 3 * shellConstant / u := by
  apply (mul_le_mul_iff_right₀ (pow_pos hu 4)).mp
  rw [mul_sum]
  refine ((sum_le_sum fun k hk ↦ ultraviolet_single hu (hs k hk)).trans
    (shell_sum hℓ hu s)).trans_eq ?_
  field_simp

theorem reference_low (hℓ : 0 < ℓ) (hu : 0 < u) :
    Low (energy ℓ) (reference ℓ) (u ^ 2) (ℓ ^ 3 * (shellConstant * u)) := by
  intro s hs
  rw [← mul_assoc]
  refine le_trans (sum_le_sum ?_) (coulomb_low hℓ hu s hs)
  intro k _
  refine (bog_le _).trans ?_
  unfold envelope energy
  by_cases hr : radius ℓ k = 0
  · simp [hr]
  exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hr)
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_plasma _))

theorem reference_nonneg (ℓ : ℝ) (k : Wave) : 0 ≤ reference ℓ k := bog_nonneg _

theorem reference_high (hℓ : 0 < ℓ) {U : ℝ} (hU : 0 < U)
    (s : Finset Wave) (hs : ∀ k ∈ s, U ^ 2 ≤ energy ℓ k) :
    ∑ k ∈ s, reference ℓ k ≤ ℓ ^ 3 * shellConstant / U := by
  refine le_trans (sum_le_sum ?_) (coulomb_high hℓ hU s hs)
  intro k hk
  refine (bog_le _).trans ?_
  have hp := (sq_pos_of_pos hU).trans_le (hs k hk)
  unfold envelope
  rw [sq (energy ℓ k)]
  exact one_div_le_one_div_of_le (mul_pos hp hp)
    (mul_le_mul_of_nonneg_left (plasma_gt_sq _).le hp.le)

theorem band_error (hℓ : 0 < ℓ) (hu : 0 < u) {U : ℝ} (hU : 0 < U) :
    |bandSum ℓ u U - boxSum ℓ| ≤ shellConstant * u + shellConstant / U := by
  let g := fun k ↦ if u ^ 2 ≤ energy ℓ k ∧ energy ℓ k < U ^ 2 then reference ℓ k else 0
  have hg : ∀ k, 0 ≤ g k := fun k ↦ by
    unfold g; split_ifs <;> simp [reference_nonneg]
  have hb : ∀ k, g k ≤ reference ℓ k := fun k ↦ by
    unfold g; split_ifs <;> simp [reference_nonneg]
  have hr := (reference_hasSum hℓ).summable
  have hgs := hr.of_nonneg_of_le hg hb
  have hpos : 0 ≤ fun k ↦ reference ℓ k - g k := fun k ↦ sub_nonneg.mpr (hb k)
  have hS : ∀ s : Finset Wave, ∑ k ∈ s, (reference ℓ k - g k) ≤
      ℓ ^ 3 * (shellConstant * u) + ℓ ^ 3 * shellConstant / U := by
    intro s
    have hx := reference_low hℓ hu (s.filter fun k ↦ energy ℓ k < u ^ 2)
      (fun k hk ↦ (mem_filter.mp hk).2)
    have hy := reference_high hℓ hU (s.filter fun k ↦ U ^ 2 ≤ energy ℓ k)
      (fun k hk ↦ (mem_filter.mp hk).2)
    refine le_trans ?_ (add_le_add hx hy)
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    have hrk := reference_nonneg ℓ k
    unfold g
    split_ifs <;> grind
  unfold bandSum boxSum
  change |(∑' k, g k) / ℓ ^ 3 - _| ≤ _
  rw [abs_sub_comm, ← sub_div, ← hr.tsum_sub hgs,
    abs_of_nonneg (div_nonneg (tsum_nonneg hpos) (by positivity)), div_le_iff₀ (by positivity)]
  exact (Real.tsum_le_of_sum_le hpos hS).trans_eq (by ring)

theorem joint_band_limit {ι : Type*} {l : Filter ι} {L lo hi : ι → ℝ}
    (hL : Tendsto L l atTop) (hl : Tendsto lo l (𝓝 0)) (hlp : ∀ᶠ i in l, 0 < lo i)
    (hh : Tendsto hi l atTop) :
    Tendsto (fun i ↦ bandSum (L i) (lo i) (hi i)) l (𝓝 depletionConstant) := by
  have hd : Tendsto (fun i ↦ bandSum (L i) (lo i) (hi i) - boxSum (L i)) l (𝓝 0) := by
    have hu : Tendsto (fun i ↦ shellConstant * lo i + shellConstant / hi i) l (𝓝 0) := by
      simpa using (hl.const_mul shellConstant).add
        ((tendsto_const_nhds (x := shellConstant)).div_atTop hh)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) ?_ hu
    filter_upwards [hL.eventually (eventually_gt_atTop 0), hlp,
      hh.eventually (eventually_gt_atTop 0)] with i hLi hlo hhi
    simp only [sub_zero, Real.norm_eq_abs]
    exact band_error hLi hlo hhi
  have hb : Tendsto (fun i ↦ boxSum (L i)) l (𝓝 depletionConstant) :=
    boxSum_limit.comp hL
  simpa only [sub_add_cancel, zero_add] using hd.add hb

end CoulombBEC
