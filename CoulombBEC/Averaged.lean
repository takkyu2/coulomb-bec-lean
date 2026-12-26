module

public import CoulombBEC.Difference

/-!
# Summing and localizing the quadratic spectral errors
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {δ η : ℝ}

theorem spread_zero (b : Box) (ψ : Amp b.N) (S : Set (Amp b.N)) :
    spread b ψ 0 S = 0 := by
  simp [spread, fSum]

theorem spread_envelope (h : Ground b ψ) (hc : Complete b S) (hd : 1 ≤ b.density)
    (p : Wave) :
    spread b ψ p S / peak b.side p ^ 3 ≤
      (12 * staticConstant / b.density) * (1 / (energy b.side p * peak b.side p))
      + 4 * excess b ψ p := by
  by_cases hp : p = 0
  · simp [hp, excess, spread_zero]
  have hh := spread_pair_bound h hc hp hd
  have hr := spread_nonneg b ψ (-p) S
  have ht := energy_pos b.side_pos hp
  have he := peak_pos b.side p
  have hh' := mul_nonneg ht.le hr
  have hn := div_pos (mul_pos (by norm_num : 0 < (2 : ℝ)) ht) b.num_pos
  have hd' := b.density_pos
  have hs := staticConstant_pos
  have hx := (mul_le_mul_of_nonneg_right
    (show energy b.side p ^ 2 ≤ peak b.side p ^ 2 by rw [peak_sq]; linarith)
    (show 0 ≤ 12 * staticConstant / b.density by positivity))
  unfold excess
  rw [div_le_iff₀ (by positivity : 0 < peak b.side p ^ 3)]
  rw [← mul_le_mul_iff_right₀ ht]
  have hi : energy b.side p *
      ((12 * staticConstant / b.density * (1 / (energy b.side p * peak b.side p)) +
       4 * ((structureFactor p ψ - targetS b.side p) / energy b.side p)) * peak b.side p ^ 3) =
      peak b.side p ^ 2 * (12 * staticConstant / b.density) +
      4 * peak b.side p ^ 3 * (structureFactor p ψ - targetS b.side p) := by
    field_simp
  rw [hi]
  simp only [div_eq_mul_inv] at hh hn hx ⊢
  linarith only [hh, hh', hn, hx]

def averageCost (d δ η : ℝ) :=
  12 * staticConstant * shellConstant / d + 16 * diffCost d δ η

theorem averaged_spread (h : Ground b ψ) (hc : Complete b S)
    (hd : 1 ≤ b.density) (hl : 0 < δ) (hu : δ ≤ 1)
    (ht : form b.side ψ ≤ foldy b.side 1 + b.volume * η) :
    Summable (fun q ↦ spread b ψ q S / peak b.side q ^ 3) ∧
      (∑' q, spread b ψ q S / peak b.side q ^ 3) ≤ b.volume * averageCost b.density δ η := by
  have hd' := b.density_pos
  have hs := staticConstant_pos
  obtain ⟨hm, hw⟩ := lattice_envelope b.side_pos
  change _ ≤ b.volume * shellConstant at hw
  have ha := (hm.hasSum.mul_left (12 * staticConstant / b.density)).add
    ((excess_sum h).mul_left 4)
  have hb := ha.summable.of_nonneg_of_le
    (fun q ↦ div_nonneg (spread_nonneg b ψ q S) (pow_pos (peak_pos b.side q) 3).le)
    (spread_envelope h hc hd)
  refine ⟨hb, (hb.tsum_le_tsum (spread_envelope h hc hd) ha.summable).trans ?_⟩
  rw [ha.tsum_eq, averageCost]
  have hv := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 12 * staticConstant / b.density)
  have hu' := tangent_upper h hd hl hu ht
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv, hu']

end CoulombBEC
