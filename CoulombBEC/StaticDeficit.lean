module

public import CoulombBEC.Foldy

/-!
# Summing the negative part of the static structure error
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N}

theorem excess_sum (h : Ground b ψ) :
    HasSum (excess b ψ) (4 * (interaction (green b.side) ψ ψ - tangent b.side 1)) := by
  obtain ⟨hs, he⟩ := coulomb_identity b.side_pos h.1 b.num_pos h.2.2.1
  have hh := (Summable.of_abs hs).hasSum.sub ((slope_sum b.side_pos).hasSum.mul_left 4)
  rw [he, tangent, mul_sub, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  convert hh using 1
  ext q
  rw [excess, targetS, slope, dispersion_one]
  ring

theorem floor_excess (h : Ground b ψ) (hd : 1 ≤ b.density) (q : Wave) :
    max 0 (-excess b ψ q) ≤ (3 * staticConstant / b.density) *
      (1 / (energy b.side q * peak b.side q)) := by
  have hc := staticConstant_pos
  have hd' := b.density_pos
  have he := peak_pos b.side q
  by_cases hq : q = 0
  · simp [hq, excess]
  have ht := energy_pos b.side_pos hq
  apply max_le (by positivity)
  rw [excess, ← neg_div, neg_sub, targetS]
  let t := energy b.side q
  let e := peak b.side q
  have hx : t / e - structureFactor q ψ ≤ 3 * t ^ 2 * deviation b ψ / (b.density * e ^ 3) :=
    static_fine h hq
  refine (div_le_div_of_nonneg_right hx ht.le).trans ?_
  have hy := (mul_le_mul (le_of_eq (peak_sq b.side q).symm)
    (deviation_bound h hd) (deviation_nonneg b ψ) (sq_nonneg _))
  have hz : t ^ 2 * deviation b ψ ≤ staticConstant * e ^ 2 := by
    unfold t e
    linarith [deviation_nonneg b ψ]
  change 3 * t ^ 2 * deviation b ψ / (b.density * e ^ 3) / t ≤
    3 * staticConstant / b.density * (1 / (t * e))
  have he' : 0 < e := he
  have ht' : 0 < t := ht
  field_simp
  linarith

theorem negative_excess (h : Ground b ψ) (hd : 1 ≤ b.density) :
    (∑' q, max 0 (-excess b ψ q)) ≤ b.volume * slopeCost / b.density := by
  have hd' := b.density_pos
  have hc := staticConstant_pos
  obtain ⟨hs, hm⟩ := lattice_envelope b.side_pos
  have ht := hs.mul_left (3 * staticConstant / b.density)
  have hl := ht.of_nonneg_of_le (fun q ↦ le_max_left 0 _) (floor_excess h hd)
  refine (hl.tsum_le_tsum (floor_excess h hd) ht).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤
    3 * staticConstant / b.density)).trans_eq ?_
  unfold Box.volume slopeCost
  ring

theorem tangent_lower (h : Ground b ψ) (hd : 1 ≤ b.density) :
    tangent b.side 1 - b.volume * slopeCost / b.density ≤
      interaction (green b.side) ψ ψ := by
  have hd' := b.density_pos
  have hc := staticConstant_pos
  have hs := excess_sum h
  have ht := (lattice_envelope b.side_pos).1.mul_left (3 * staticConstant / b.density)
  have hl := ht.of_nonneg_of_le (fun q ↦ le_max_left 0 _) (floor_excess h hd)
  have hh := hs.summable.neg.tsum_le_tsum (fun q ↦ le_max_right _ _) hl
  have hh' : - (4 * (interaction (green b.side) ψ ψ - tangent b.side 1)) ≤
      ∑' q, max 0 (-excess b ψ q) := hs.neg.tsum_eq.symm.trans_le hh
  have h0 : 0 ≤ ∑' q, max 0 (-excess b ψ q) := tsum_nonneg fun _ ↦ le_max_left _ _
  linarith only [hh', h0, negative_excess h hd]

theorem scaled_tangent_lower {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (h : Ground (b.rescale hr) ψ) (hd : 1 ≤ b.density) :
    tangent b.side (r ^ 4) - b.volume * slopeCost / b.density ≤
      interaction (green b.side) ψ ψ := by
  have hh := tangent_lower h (b.high_rescale hr hr' hd)
  rw [b.volume_rescale hr, b.density_rescale hr] at hh
  change tangent (r * b.side) 1 - r ^ 3 * b.volume * slopeCost / (b.density / r ^ 3)
      ≤ interaction (green (r * b.side)) ψ ψ at hh
  rw [interaction_rescale b.side hr] at hh
  rw [tangent_scale b.side hr]
  have h1 := mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr' (n := 4))
    (div_pos (mul_pos b.vol_pos slopeCost_pos) b.density_pos).le
  have h2 := div_le_div_of_nonneg_right hh (sq_nonneg r)
  rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hr).ne', sub_div] at h2
  refine le_trans (sub_le_sub_left ?_ _) h2
  convert h1 using 1
  · field_simp
  · ring

end CoulombBEC
