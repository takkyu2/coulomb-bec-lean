module

public import CoulombBEC.CenterKernel

/-!
# First and mixed differences of the bounded reference at the required tube scale
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {x y z : Site} {R T : ℝ}

def diffPrice (T : ℝ) := T * cloudConstant 1 * (16*T)^2
def pairPrice (T : ℝ) := T^2 * cloudConstant 2 * (16*(2*T))^3

theorem diffPrice_pos (ht : 0 < T) : 0 < diffPrice T := by
  have := cloudConstant_pos 1
  unfold diffPrice
  positivity

theorem pairPrice_pos (ht : 0 < T) : 0 < pairPrice T := by
  have := cloudConstant_pos 2
  unfold pairPrice
  positivity

theorem Reference.step (hl : 1 < b.side/2) (ht : 1 ≤ T) (x : Site)
    (hy : siteRadius b.side y ≤ T) :
    |centerKernel b (x+y) - centerKernel b x| ≤
      diffPrice T / (1 + siteRadius b.side x)^2 := by
  obtain ⟨R,c,U,hr,hx,hu,he⟩ := broad_local hl ht x
  have hm := (hu.diff b.side_pos y).bound b.side_pos hr x
  have hv : spaceStep y U x = centerKernel b (x+y) - centerKernel b x := by
    rw [spaceStep,he (x+y) (by rwa [add_sub_cancel_left]),he x
      (by rw [sub_self,siteRadius_zero]; linarith),centerKernel,centerKernel]
    ring
  rw [hv,one_mul] at hm
  have hp := radius_nn b.side_pos x
  have hh := cloudConstant_pos 1
  have ht' := zero_lt_one.trans_le ht
  refine hm.trans ((mul_le_mul_of_nonneg_right hy (by positivity)).trans ?_)
  change T * (cloudConstant 1 / R^2) ≤ _
  rw [diffPrice,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2)
    (mul_pos ht' hh).le]

theorem Reference.mixed (hl : 1 < b.side/2) (ht : 1 ≤ T) (x : Site)
    (hy : siteRadius b.side y ≤ T) (hz : siteRadius b.side z ≤ T) :
    |centerKernel b (x+z+y) - centerKernel b (x+z) -
      (centerKernel b (x+y) - centerKernel b x)| ≤
      pairPrice T / (1 + siteRadius b.side x)^3 := by
  obtain ⟨R,c,U,hr,hx,hu,he⟩ := broad_local hl (show 1 ≤ 2*T by linarith) x
  have hm := ((hu.diff b.side_pos y).diff b.side_pos z).bound b.side_pos hr x
  have hv : spaceStep z (spaceStep y U) x =
      centerKernel b (x+z+y) - centerKernel b (x+z) -
      (centerKernel b (x+y) - centerKernel b x) := by
    have hh : siteRadius b.side (x+z+y-x) ≤ 2*T := by
      rw [show x+z+y-x = z+y by abel]
      exact (siteRadius_add b.side_pos z y).trans (by linarith)
    simp only [spaceStep,he (x+z+y) hh,he (x+z) (by rw [add_sub_cancel_left]; linarith),
      he (x+y) (by rw [add_sub_cancel_left]; linarith),he x
      (by rw [sub_self,siteRadius_zero]; linarith),centerKernel]
    ring
  rw [hv,one_mul] at hm
  have hp := radius_nn b.side_pos x
  have hh := cloudConstant_pos 2
  have ht' := zero_lt_one.trans_le ht
  have hq : siteRadius b.side y * siteRadius b.side z ≤ T^2 :=
    (mul_le_mul hy hz (radius_nn b.side_pos z) ht'.le).trans_eq (sq T).symm
  refine hm.trans ((mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_)
  change T^2 * (cloudConstant 2 / R^3) ≤ _
  rw [pairPrice,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 3)
    (mul_pos (pow_pos ht' 2) hh).le]

end CoulombBEC
