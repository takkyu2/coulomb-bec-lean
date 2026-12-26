module

public import CoulombBEC.TailFieldCost

/-!
# Lipschitz estimates for the radial multiplier, including the sharp cutoff boundary
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

def lipCost (R : ℝ) (m : ℕ) := 2 * tailCost R (m+1) + tailCost R m

theorem lipCost_pos (R : ℝ) (m : ℕ) : 0 < lipCost R m :=
  add_pos (mul_pos zero_lt_two (tailCost_pos ..)) (tailCost_pos ..)

theorem rim (hR : 0 < R) (hp : 0 < radius ℓ p) (hL : (radius ℓ p)⁻¹ ≤ L^2)
    (m : ℕ) (q : Wave) :
    |energy ℓ q ^ m * finiteFactor ℓ R L q - energy ℓ q ^ m * smoothFactor ℓ R q| ≤
      tailCost R (m+1) * radius ℓ p := by
  have hx := tailCost_pos R (m+1)
  unfold finiteFactor
  split
  · simpa using (mul_pos hx hp).le
  rename_i hq
  have hu := hL.trans_lt (lt_of_not_ge hq)
  have hw : 1 ≤ energy ℓ q * radius ℓ p := (inv_le_iff_one_le_mul₀ hp).mp hu.le
  rw [mul_zero,zero_sub,abs_neg,abs_mul,abs_pow,abs_of_nonneg (energy_nonneg _ _)]
  have := energy_nonneg ℓ q
  refine (le_mul_of_one_le_right (by positivity) hw).trans ?_
  have he : energy ℓ q ^ (m+1) * |smoothFactor ℓ R q| ≤ tailCost R (m+1) := by
    rw [energy,← pow_mul]
    exact coreTail_bound hR _ _
  rw [pow_succ] at he
  exact (mul_le_mul_of_nonneg_right he hp.le).trans_eq' (by ring)

theorem factor_difference (hR : 0 < R) (hp : 0 < radius ℓ p)
    (hL : (radius ℓ p)⁻¹ ≤ L^2) (m : ℕ) (q : Wave) :
    |energy ℓ q ^ m * finiteFactor ℓ R L q -
      energy ℓ (p-q) ^ m * finiteFactor ℓ R L (p-q)| ≤ lipCost R m * radius ℓ p := by
  have hh := coreTail_lip hR m (point (mesh ℓ) q) (-point (mesh ℓ) (p-q))
  have hu : point (mesh ℓ) q - -point (mesh ℓ) (p-q) = point (mesh ℓ) p := by
    ext i
    simp only [point,PiLp.sub_apply,PiLp.neg_apply,Pi.sub_apply,Int.cast_sub]
    ring
  rw [hu,norm_neg,coreTail_even,pow_mul,pow_mul] at hh
  change |energy ℓ q ^ m * smoothFactor ℓ R q -
      energy ℓ (p-q) ^ m * smoothFactor ℓ R (p-q)| ≤ tailCost R m * radius ℓ p at hh
  have ha := rim hR hp hL m q
  have hb := rim hR hp hL m (p-q)
  rw [abs_sub_comm] at hb
  unfold lipCost
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hh).1,(abs_le.mp hh).2]

end Zoom

end CoulombBEC
