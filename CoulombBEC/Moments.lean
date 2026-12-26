module

public import CoulombBEC.Current
public import CoulombBEC.Spectrum

/-!
# The current amplitude and first three density moments
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)}

theorem current_coefficient (h : Ground b ψ) (hc : Family b S) (p : Wave) (i : S) :
    dot i.val (current b.side p ψ) = gap b ψ i.val * dot i.val (densityMode p ψ) := by
  have hi := hc.eigen i
  rw [dot_swap, ← h.eigen.current_eq _ hi.1 hi.2.1 p, shiftForm_swap,
    hi.pairing _ _ (h.1.density p) (h.2.1.density p)]
  rfl

theorem response_second (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    HasSum (fun i : S ↦ weightAt b ψ p i.val * gap b ψ i.val ^ 2)
      (mass (current b.side p ψ) / b.N) := by
  convert (hc.parseval (h.eigen.regular.current p) (h.2.1.current b.side p)).div_const
    (b.N : ℝ) using 1
  ext i
  rw [weightAt, current_coefficient h hc.1]
  ring

theorem response_third (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    HasSum (fun i : S ↦ weightAt b ψ p i.val * gap b ψ i.val ^ 3)
      (currentForm b ψ p / b.N) := by
  unfold currentForm
  convert (hc.energy_parseval h (h.eigen.regular.current p) (h.2.1.current b.side p)).div_const
    (b.N : ℝ) using 1
  ext i
  rw [weightAt, current_coefficient h hc.1, gap]
  ring

theorem fSum_second (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    Integrable (fun x ↦ x ^ 2) (fSum (energy b.side p) (response b ψ p S)) ∧
    (∫ x, x ^ 2 ∂fSum (energy b.side p) (response b ψ p S)) =
      currentForm b ψ p / b.N / energy b.side p := by
  let _ := hc.1.countable
  rw [fSum_response]
  apply lines_integral (fun i ↦ mul_nonneg (weightAt_nonneg _ _ _ _)
    (div_nonneg (h.gap_nonneg hc.1 i) (energy_nonneg _ _)))
  convert (response_third h hc p).div_const (energy b.side p) using 1
  ext i
  unfold gap
  ring

end CoulombBEC
