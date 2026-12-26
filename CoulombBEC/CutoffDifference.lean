module

public import CoulombBEC.ShiftedCubes

/-!
# Uniform weighted difference of the two regularized Coulomb factors
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

def diffCost (R : ℝ) :=
  64*(lipCost R 0 ^ 2 + 2*(lipCost R 3 ^ 2 + 10*21^2*smoothSize R))

theorem diffCost_pos (R : ℝ) : 0 < diffCost R := by
  have := smoothSize_pos R
  unfold diffCost
  positivity

theorem diff_power (hR : 0 < R) (hp : 0 < radius ℓ p) (hL : (radius ℓ p)⁻¹ ≤ L^2)
    (m : ℕ) (q : Wave) :
    (energy ℓ q ^ m * finiteFactor ℓ R L q -
      energy ℓ (p-q) ^ m * finiteFactor ℓ R L (p-q))^2 ≤
      lipCost R m ^ 2 * energy ℓ p := by
  rw [show energy ℓ p = radius ℓ p ^ 2 from rfl,← mul_pow]
  exact sq_le_sq.mpr ((factor_difference hR hp hL m q).trans (le_abs_self _))

theorem diff_bound (hR : 0 < R) (hp : 0 < radius ℓ p) (hL : (radius ℓ p)⁻¹ ≤ L^2)
    (ht : energy ℓ p ≤ 1) (q : Wave) :
    (1+energy ℓ q)^5 * energy ℓ q *
      (finiteFactor ℓ R L q - finiteFactor ℓ R L (p-q))^2 ≤ diffCost R * energy ℓ p := by
  have hh := modeFactor_shift ℓ p (p-q)
  rw [sub_sub_cancel] at hh
  have hv := energy_nonneg ℓ (p-q)
  have hu := energy_nonneg ℓ q
  have he := energy_nonneg ℓ p
  have hf : energy ℓ q ≤ 4*(1+energy ℓ (p-q)) := by
    refine (le_add_of_nonneg_left zero_le_one).trans (hh.trans ?_)
    exact mul_le_mul_of_nonneg_right (by unfold modeFactor; linarith) (by positivity)
  have hz := cube_error hu hv he hf (radius_difference_sq ℓ p q) (finiteFactor_le hR ℓ L (p-q))
  have := smoothSize_pos R
  refine factor_error hu he (sq_nonneg _) (sq_nonneg _) ?_ (diff_power hR hp hL 3 q)
    (hz.trans_eq (by ring)) (by positivity)
  simpa only [pow_zero,one_mul] using diff_power hR hp hL 0 q

end Zoom

end CoulombBEC
