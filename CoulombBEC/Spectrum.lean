module

public import CoulombBEC.Lines
public import CoulombBEC.Parity

/-!
# The many-particle longitudinal density spectral measure
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open scoped ENNReal

variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)}

theorem weightAt_nonneg (b : Box) (ψ : Amp b.N) (p : Wave) (g : Amp b.N) :
    0 ≤ weightAt b ψ p g := div_nonneg (sq_nonneg _) b.num_pos.le

theorem response_nonneg (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    response b ψ p S (Set.Iio 0) = 0 :=
  lines_positive (fun i ↦ h.gap_nonneg hc.1 i) _

theorem response_total (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    response b ψ p S Set.univ = ENNReal.ofReal (structureFactor p ψ) :=
  lines_mass _ (fun _ ↦ weightAt_nonneg _ _ _ _)
    ((hc.parseval (h.1.density p) (h.2.1.density p)).div_const b.N)

theorem response_moment (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    HasSum (fun i : S ↦ weightAt b ψ p i.val * gap b ψ i.val)
      (shiftForm b.side (form b.side ψ) (densityMode p ψ) (densityMode p ψ) / b.N) := by
  convert (hc.energy_parseval h (h.1.density p) (h.2.1.density p)).div_const
    (b.N : ℝ) using 1
  ext i
  unfold weightAt gap
  ring

theorem response_first (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    Integrable (fun x ↦ x) (response b ψ p S) ∧
    (∫ x, x ∂response b ψ p S) =
      shiftForm b.side (form b.side ψ) (densityMode p ψ) (densityMode p ψ) / b.N := by
  let _ := hc.1.countable
  exact lines_integral (fun i ↦ weightAt_nonneg _ _ _ _) (response_moment h hc p)

theorem response_pair_sum (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    (∫ x, x ∂response b ψ p S) + (∫ x, x ∂response b ψ (-p) S) = 2 * energy b.side p := by
  rw [(response_first h hc p).2, (response_first h hc (-p)).2, ← add_div, h.eigen.pair_sum]
  have := b.num_pos
  field_simp

theorem response_fsum (h : Ground b ψ) (hp : Parity ψ) (hc : Complete b S) (p : Wave) :
    (∫ x, x ∂response b ψ p S) = energy b.side p := by
  rw [(response_first h hc p).2, signed_fsum h.eigen hp]
  have := b.num_pos
  field_simp

theorem fSum_response (b : Box) (ψ : Amp b.N) (p : Wave) (S : Set (Amp b.N)) :
    fSum (energy b.side p) (response b ψ p S) =
      lines (fun i : S ↦ gap b ψ i.val)
        (fun i ↦ weightAt b ψ p i.val * (gap b ψ i.val / energy b.side p)) :=
  lines_weighted _ _ (fun _ ↦ weightAt_nonneg _ _ _ _)

theorem fSum_probability (h : Ground b ψ) (hr : Parity ψ) (hc : Complete b S)
    {p : Wave} (hp : p ≠ 0) :
    IsProbabilityMeasure (fSum (energy b.side p) (response b ψ p S)) := by
  have ht := energy_pos b.side_pos hp
  have hw (i : S) : 0 ≤ weightAt b ψ p i.val * (gap b ψ i.val / energy b.side p) :=
    mul_nonneg (weightAt_nonneg _ _ _ _) (div_nonneg (h.gap_nonneg hc.1 i) ht.le)
  have ht' := (response_moment h hc p).div_const (energy b.side p)
  rw [← (response_first h hc p).2, response_fsum h hr hc, div_self ht.ne'] at ht'
  simp_rw [mul_div_assoc] at ht'
  constructor
  rw [fSum_response, lines_mass _ hw ht', ENNReal.ofReal_one]

theorem canonical_response (b : Box) : ∃ ψ S, Ground b ψ ∧ Parity ψ ∧ Complete b S ∧
    ∀ p : Wave, p ≠ 0 →
      response b ψ p S (Set.Iio 0) = 0 ∧
      response b ψ p S Set.univ = ENNReal.ofReal (structureFactor p ψ) ∧
      Integrable (fun x ↦ x) (response b ψ p S) ∧
      (∫ x, x ∂response b ψ p S) = energy b.side p ∧
      IsProbabilityMeasure (fSum (energy b.side p) (response b ψ p S)) := by
  obtain ⟨ψ, h, hr⟩ := parity_ground_exists b
  obtain ⟨S, hc⟩ := complete_exists b
  exact ⟨ψ, S, h, hr, hc, fun p hp ↦ ⟨response_nonneg h hc p, response_total h hc p,
    (response_first h hc p).1, response_fsum h hr hc p, fSum_probability h hr hc hp⟩⟩

end CoulombBEC
