module

public import CoulombBEC.ReturningFit
public import CoulombBEC.LocalLimit
public import CoulombBEC.Loss

/-!
# A universal bound for the within-face jump, independent of the chosen window width
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

def scale := √(2+4*numberConstant)
def localBill := (scale + 1)^2

theorem localBill_pos : 0 < localBill := by unfold localBill scale; positivity

theorem translate_loss (h : Ground b ψ) (hF : RealWave F ψ) (r : Site) :
    translationCost F r = 2 * coherenceLoss (occupation ψ) r := by
  exact (hF.translation_sum r).unique (((loss_series h.1.occupation_number.summable r).mul_left 2
    ).congr_fun fun p ↦ by rw [chord_identity,mul_assoc])

theorem reference_loss (b : Box) (r : Site) :
    coherenceLoss (reference b.side) r ≤ 2 * (b.volume * numberConstant) := by
  have hs := reference_hasSum b.side_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (boxSum_number b) b.vol_pos.le) zero_le_two)
  exact hasSum_le (fun p ↦ mul_le_mul_of_nonneg_right
    (by linarith only [(abs_le.mp (waveCos_le r p)).1] : 1-waveCos r p ≤ 2)
    (reference_nonneg ..)) (loss_series hs.summable r) (hs.mul_left 2)

theorem step_budget (h : Ground b ψ) (hF : RealWave F ψ) (r : Site)
    (hc : coherenceDifference b ψ r ≤ 1) : len b (step b F r) ≤ scale := by
  have he := (div_le_iff₀ b.vol_pos).mp hc
  have hn := numberConstant_pos
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [len_step,translate_loss h hF,sq_sqrt (by positivity),div_le_iff₀ b.vol_pos]
  linarith only [he,reference_loss b r]

end Walk

end CoulombBEC
