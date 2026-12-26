module

public import CoulombBEC.FoldyLower

/-!
# Control of the Coulomb weighted static error from a variational upper bound
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {δ η : ℝ}

theorem tangent_upper (h : Ground b ψ) (hd : 1 ≤ b.density) (hl : 0 < δ) (hu : δ ≤ 1)
    (ht : form b.side ψ ≤ foldy b.side 1 + b.volume * η) :
    interaction (green b.side) ψ ψ - tangent b.side 1 ≤
      b.volume * diffCost b.density δ η := by
  have hf := foldy_lower_coupled (b := b) hd (sub_nonneg.mpr hu) (sub_le_self _ hl.le)
    h.1 h.2.1 h.2.2.1
  have hg := foldy_increment b.side_pos one_pos (sub_nonneg.mpr hu)
  simp only [one_pow, sub_sub_cancel, div_one] at hg
  change _ ≤ _ * (b.volume * shellConstant) at hg
  have hs := mul_nonneg hl.le (div_pos (mul_pos b.vol_pos slopeCost_pos) b.density_pos).le
  rw [diffCost, ← mul_div_assoc, le_div_iff₀ hl]
  unfold coupled at hf
  unfold form at ht
  simp only [div_eq_mul_inv] at hf hg ht hs ⊢
  linarith only [hf, hg, ht, hs]

theorem weighted_static (h : Ground b ψ) (hd : 1 ≤ b.density) (hl : 0 < δ) (hu : δ ≤ 1)
    (ht : form b.side ψ ≤ foldy b.side 1 + b.volume * η) :
    (∑' q, |excess b ψ q|) ≤ b.volume * staticCost b.density δ η := by
  have hh := excess_sum h
  have hm := (lattice_envelope b.side_pos).1.mul_left (3 * staticConstant / b.density)
  have hs := hm.of_nonneg_of_le (fun q ↦ le_max_left 0 _) (floor_excess h hd)
  have he : (fun q ↦ |excess b ψ q|) = fun q ↦ excess b ψ q + 2 * max 0 (-excess b ψ q) := by
    ext q
    rcases le_total (excess b ψ q) 0 with hq | hq
    · rw [abs_of_nonpos hq, max_eq_right (neg_nonneg.mpr hq)]
      ring
    rw [abs_of_nonneg hq, max_eq_left (neg_nonpos.mpr hq)]
    ring
  rw [he, (hh.add (hs.hasSum.mul_left 2)).tsum_eq, staticCost]
  have hn := negative_excess h hd
  have hu' := tangent_upper h hd hl hu ht
  simp only [div_eq_mul_inv] at hn hu' ⊢
  linarith only [hn, hu']

theorem kinetic_reference {ℓ : ℝ} (hℓ : 0 < ℓ) :
    HasSum (fun q ↦ energy ℓ q * reference ℓ q) (foldy ℓ 1 - tangent ℓ 1) := by
  unfold foldy tangent
  convert (zeroPoint_sum hℓ).hasSum.sub (slope_sum hℓ).hasSum using 1
  ext q
  by_cases hq : q = 0
  · simp [hq, zeroPoint, slope]
  have ht := energy_pos hℓ hq
  have hr : radius ℓ q ≠ 0 := by
    intro he
    simp [energy, he] at ht
  rw [zeroPoint, ite_eq_right ht.ne', slope, dispersion_one]
  unfold reference energy peak
  rw [radial_bog hr]
  have hm := plasma_pos (radius ℓ q)
  field_simp
  ring

theorem kinetic_close (h : Ground b ψ) (hd : 1 ≤ b.density) (hl : 0 < δ) (hu : δ ≤ 1)
    (hη : 0 ≤ η) (ht : form b.side ψ ≤ foldy b.side 1 + b.volume * η) :
    |kinetic b.side ψ - (∑' q, energy b.side q * reference b.side q)| ≤
      b.volume * (η + slopeCost / b.density + diffCost b.density δ η) := by
  have h1 := tangent_lower h hd
  have h2 := tangent_upper h hd hl hu ht
  have h3 := foldy_lower h hd
  have hc := slopeCost_pos
  have hb := b.density_pos
  have hh := shellConstant_pos
  have h4 := mul_nonneg b.vol_pos.le hη
  have h5 := mul_nonneg b.vol_pos.le (show 0 ≤ diffCost b.density δ η by
    unfold diffCost; positivity)
  rw [(kinetic_reference b.side_pos).tsum_eq]
  unfold form at ht h3
  simp only [div_eq_mul_inv] at ht h1 h2 h3 h4 h5 ⊢
  exact abs_le.mpr ⟨by linarith only [h2,h3,h4], by linarith only [ht,h1,h5]⟩

end CoulombBEC
