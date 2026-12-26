module

public import CoulombBEC.CorrectedSpread
public import CoulombBEC.ResidualIncidence

/-!
# The exact four-term estimate in a single block of excitation energies
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

/-- On a block, the squared lower edge controls the regular and force terms,
and the fourth power of the upper edge pays for the transport term. -/
def Within (e K w : ℝ) := e*K^6 ≤ w+e ∧ w ≤ e*(2*K)^6

theorem line_cost {w e K x r u v d : ℝ} (hw : 0 ≤ w) (he : 0 < e)
    (hK : Within e K w)
    (h : r + (u + w^2*v) = w * ((w^2 - e^2) * x - d)) :
    (e*K^6)^2 * (w * ((w-e)*x)^2) ≤
      4 * ((u^2/w + (e*(2*K)^6)^4 * (v^2/w)) + (r^2/w + w*d^2)) := by
  rcases hw.eq_or_lt with hw | hw
  · subst w
    simp
  have hz : r + u + w^2*v + w*d = w*(w+e)*((w-e)*x) := by
    linear_combination h
  have hh := four_squares r u (w^2*v) (w*d)
  rw [hz] at hh
  have hu : (w^2*v)^2 ≤ (e*(2*K)^6)^4 * v^2 := by
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hK.2 4) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK.1 2)
    (by positivity : 0 ≤ w*((w-e)*x)^2)).trans ?_
  apply (mul_le_mul_iff_right₀ hw).mp
  simp only [mul_add w, mul_div_cancel₀ _ hw.ne',mul_left_comm w ((e*(2*K)^6)^4),
    mul_left_comm w 4]
  linear_combination hh + 4 * hu

end Zoom

end CoulombBEC
