module

public import CoulombBEC.Bootstrap

/-!
# From the static structure error to the spread of the normalized f-sum
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {p : Wave}

theorem peak_pos (ℓ : ℝ) (p : Wave) : 0 < peak ℓ p := plasma_pos _

theorem peak_sq (ℓ : ℝ) (p : Wave) : peak ℓ p ^ 2 = 1 + energy ℓ p ^ 2 := by
  rw [peak, plasma_sq, energy]
  ring

@[simp] theorem peak_neg (ℓ : ℝ) (p : Wave) : peak ℓ (-p) = peak ℓ p := by
  have := peak_pos ℓ p
  have hh := peak_pos ℓ (-p)
  have h := peak_sq ℓ (-p)
  rw [energy_neg, ← peak_sq] at h
  nlinarith

theorem spread_nonneg (b : Box) (ψ : Amp b.N) (p : Wave) (S : Set (Amp b.N)) :
    0 ≤ spread b ψ p S := integral_nonneg fun _ ↦ sq_nonneg _

def densityEnergy (b : Box) (ψ : Amp b.N) (p : Wave) :=
  shiftForm b.side (form b.side ψ) (densityMode p ψ) (densityMode p ψ) / b.N

theorem shifted_moment (h : Ground b ψ) (hc : Complete b S) (p : Wave) (e : ℝ) :
    HasSum (fun i : S ↦ weightAt b ψ p i.val * gap b ψ i.val * (gap b ψ i.val - e) ^ 2)
      (currentForm b ψ p / b.N - 2 * e * (mass (current b.side p ψ) / b.N) +
        e ^ 2 * densityEnergy b ψ p) := by
  unfold densityEnergy
  convert ((response_third h hc p).sub ((response_second h hc p).mul_left (2 * e))).add
    ((response_moment h hc p).mul_left (e ^ 2)) using 1
  ext i
  ring

theorem spread_integral (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    Integrable (fun x ↦ (x - peak b.side p) ^ 2)
      (fSum (energy b.side p) (response b ψ p S)) ∧
    spread b ψ p S = (currentForm b ψ p / b.N -
      2 * peak b.side p * (mass (current b.side p ψ) / b.N) +
        peak b.side p ^ 2 * densityEnergy b ψ p) / energy b.side p := by
  let _ := hc.1.countable
  rw [spread, fSum_response]
  apply lines_integral (fun i ↦ mul_nonneg (weightAt_nonneg _ _ _ _)
    (div_nonneg (h.gap_nonneg hc.1 i) (energy_nonneg _ _)))
  convert (shifted_moment h hc p (peak b.side p)).div_const (energy b.side p) using 1
  ext i
  unfold gap
  ring

theorem spread_tangent (h : Ground b ψ) (hc : Complete b S) (hp : p ≠ 0) :
    energy b.side p * spread b ψ p S ≤ currentForm b ψ p / b.N -
      3 * peak b.side p ^ 2 * densityEnergy b ψ p +
      2 * peak b.side p ^ 3 * structureFactor p ψ := by
  let e := peak b.side p
  have hs : HasSum (fun i : S ↦ weightAt b ψ p i.val) (structureFactor p ψ) :=
    (hc.parseval (h.1.density p) (h.2.1.density p)).div_const (b.N : ℝ)
  have h1 := shifted_moment h hc p e
  have h2 := ((response_third h hc p).sub
    ((response_moment h hc p).mul_left (3 * e ^ 2))).add (hs.mul_left (2 * e ^ 3))
  rw [(spread_integral h hc p).2, mul_div_cancel₀ _ (energy_pos b.side_pos hp).ne']
  change currentForm b ψ p / b.N - 2 * e * (mass (current b.side p ψ) / b.N) +
    e ^ 2 * densityEnergy b ψ p ≤ currentForm b ψ p / b.N -
      3 * e ^ 2 * densityEnergy b ψ p + 2 * e ^ 3 * structureFactor p ψ
  rw [← h1.tsum_eq]
  unfold densityEnergy
  rw [← h2.tsum_eq]
  refine h1.summable.tsum_le_tsum ?_ h2.summable
  intro i
  have hnn := mul_nonneg (weightAt_nonneg b ψ p i.val)
    (mul_nonneg (show 0 ≤ e from (peak_pos _ _).le) (sq_nonneg (gap b ψ i.val - e)))
  linarith only [hnn]

theorem densityEnergy_pair (h : Ground b ψ) (p : Wave) :
    densityEnergy b ψ p + densityEnergy b ψ (-p) = 2 * energy b.side p := by
  rw [densityEnergy, densityEnergy, ← add_div, h.eigen.pair_sum]
  have := b.num_pos
  field_simp

theorem normalized_third (h : Ground b ψ) (hp : p ≠ 0) (hd : 1 ≤ b.density) :
    currentForm b ψ p / b.N + currentForm b ψ (-p) / b.N ≤
      2 * energy b.side p * (peak b.side p ^ 2 - 1 / b.N) +
        12 * energy b.side p ^ 2 * staticConstant / b.density := by
  have ht := energy_pos b.side_pos hp
  have hn := b.num_pos
  have hd' := b.density_pos
  rw [← add_div, peak_sq]
  refine (div_le_div_of_nonneg_right (third_upper h hp) hn.le).trans ?_
  have hz := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (deviation_bound h hd)
      (show 0 ≤ 12 * energy b.side p ^ 2 by positivity)) hd'.le
  refine le_trans ?_ (add_le_add le_rfl hz)
  apply le_of_eq
  field_simp
  ring

/-- A modewise quantitative estimate, retaining the static excess. -/
theorem spread_pair_bound (h : Ground b ψ) (hc : Complete b S) (hp : p ≠ 0)
    (hd : 1 ≤ b.density) :
    energy b.side p * (spread b ψ p S + spread b ψ (-p) S) ≤
      12 * energy b.side p ^ 2 * staticConstant / b.density -
        2 * energy b.side p / b.N +
        4 * peak b.side p ^ 3 * (structureFactor p ψ - targetS b.side p) := by
  have h1 := spread_tangent h hc hp
  have h2 := spread_tangent h hc (neg_ne_zero.mpr hp)
  rw [energy_neg, peak_neg, structure_neg h.1] at h2
  have ht := normalized_third h hp hd
  have he := peak_pos b.side p
  have hh := congrArg (fun x ↦ peak b.side p ^ 2 * x) (densityEnergy_pair h p)
  have hx : 4 * peak b.side p ^ 3 * (structureFactor p ψ - targetS b.side p) =
      4 * peak b.side p ^ 3 * structureFactor p ψ -
      4 * peak b.side p ^ 2 * energy b.side p := by
    rw [targetS]
    field_simp
  rw [hx]
  simp only [div_eq_mul_inv] at ht h1 h2 ⊢
  linarith only [ht, hh, h1, h2]

end CoulombBEC
