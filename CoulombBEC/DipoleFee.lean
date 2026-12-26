module

public import CoulombBEC.ShiftCost

/-!
# Localizing the cost of the signed reallocation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}

def nearbyFee := 2*markPrice + 4*dropHeight 1
def surveyFee := 2*tiltKinetic + 3*roundingCost + pointAverageCost 1*2

theorem nearbyFee_nn : 0 ≤ nearbyFee :=
  add_nonneg (mul_nonneg zero_le_two markPrice_nn)
    (mul_nonneg (by norm_num) (dropHeight_pos zero_lt_one).le)

theorem surveyFee_nn : 0 ≤ surveyFee :=
  add_nonneg (add_nonneg (mul_nonneg zero_le_two tiltKinetic_nn)
    (mul_nonneg (by norm_num) roundingCost_pos.le)) (mul_nonneg pointCost_pos.le zero_le_two)

namespace CloudDipoles
variable (h : CloudDipoles b z a μ e)
include h

omit [Fintype Q] in
theorem single_deviation (X : Torus b.N) (q : Q) (i : Fin b.N) :
    cloudDeviation b a e X i q ≤
      4*dropHeight 1 * reached b.side 4 (site X i-z q) + 2*roundingCost/b.volume := by
  let T := 2*dropHeight 1 * reached b.side 4 (site X i-z q) + roundingCost/b.volume
  have hn : 0 ≤ T := add_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (dropHeight_pos zero_lt_one).le) (reached_nn _ _ _)) (div_pos roundingCost_pos b.vol_pos).le
  have he (y : J) : probeToll b (site X i-a y) * |e q y| ≤ T * |e q y| := by
    by_cases hy : e q y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
      (reached_mono ?_) (mul_nonneg zero_le_two (dropHeight_pos zero_lt_one).le)) le_rfl)
      (abs_nonneg _)
    intro hx
    have ht := h.localize q y hy
    unfold AtPocket at ht
    have hj := siteRadius_sub b.side_pos (site X i) (z q) (a y)
    rw [radius_flip _ (z q) _] at hj
    linarith only [ht,hj,hx]
  unfold cloudDeviation
  refine (sum_le_sum fun y _ ↦ he y).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h.mass q) hn).trans_eq (by unfold T; ring)

theorem total_deviation (X : Torus b.N) :
    ∑ i, ∑ q, cloudDeviation b a e X i q ≤
      4*dropHeight 1 * markFoot b z X + 2*roundingCost*b.density*Fintype.card Q := by
  rw [sum_comm]
  refine (sum_le_sum fun q _ ↦ sum_le_sum fun i _ ↦ h.single_deviation X q i).trans_eq ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
    markFoot,Box.density]
  ring

theorem fee (m : SpatialRule b s a μ) (hd : 1 ≤ b.density) (hu : ProbeTilt b u)
    (X : Torus b.N) :
    probingFee b a e (markedPockets b z) (dipoleLaw b z a μ e u) X ≤
      nearbyFee * markFoot b z X + surveyFee * b.density * Fintype.card Q +
      4*b.density * (∑ q, realDir b.side (u q) X) +
      b.density*(∑ q, ∑ r, mutualProbes b.side a e q r) := by
  have hc := mul_le_mul_of_nonneg_left (h.apart.marks_sum X) roundingCost_pos.le
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg pointCost_pos.le zero_le_two)) (Nat.cast_nonneg (α:=ℝ) (Fintype.card Q))
  unfold probingFee nearbyFee surveyFee
  linarith only [hc,hp,h.expense m hd hu X,h.total_deviation X]

end CloudDipoles

end CoulombBEC
