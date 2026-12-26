module

public import CoulombBEC.BridgeLayout

/-!
# A single affine allowance bounds the bridge mass, the incoming singularity and the clock test
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

def actionLimit (B T K τ x : ℝ) := tiltPrice B τ (exteriorBudget B T (K+x))
def contactLimit (B T K τ x : ℝ) := opponentCost B τ (actionLimit B T K τ x)
def tagLimit (B T K τ x : ℝ) := logPrice B τ (exteriorBudget B T (K+x)) + selfPrice

def affineAllowance (f : ℝ → ℝ) := |f 0| + |f 1-f 0|

theorem affineAllowance_nn (f : ℝ → ℝ) : 0 ≤ affineAllowance f :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem affineAllowance_bound (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (he : f x = f 0 + (f 1-f 0)*x) :
    f x ≤ affineAllowance f * (1+x) := by
  have h := mul_le_mul_of_nonneg_right (le_abs_self (f 1-f 0)) hx
  unfold affineAllowance
  linarith only [he,h,le_abs_self (f 0),abs_nonneg (f 1-f 0),mul_nonneg (abs_nonneg (f 0)) hx]

def bridgeAllowance (B T K τ : ℝ) := 1 + affineAllowance (actionLimit B T K τ) +
  affineAllowance (contactLimit B T K τ) + affineAllowance (tagLimit B T K τ)

theorem bridgeAllowance_one (B T K τ : ℝ) : 1 ≤ bridgeAllowance B T K τ := by
  unfold bridgeAllowance
  exact ((le_add_of_nonneg_right (affineAllowance_nn _)).trans
    (le_add_of_nonneg_right (affineAllowance_nn _))).trans
      (le_add_of_nonneg_right (affineAllowance_nn _))

theorem bridgeAllowance_bound (B T K τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    actionLimit B T K τ x ≤ bridgeAllowance B T K τ * (1+x) ∧
    contactLimit B T K τ x ≤ bridgeAllowance B T K τ * (1+x) ∧
    tagLimit B T K τ x ≤ bridgeAllowance B T K τ * (1+x) := by
  have ha := affineAllowance_nn (actionLimit B T K τ)
  have hb := affineAllowance_nn (contactLimit B T K τ)
  have hc := affineAllowance_nn (tagLimit B T K τ)
  refine ⟨?_,?_,?_⟩
  · refine (affineAllowance_bound (actionLimit B T K τ) hx ?_).trans
      (mul_le_mul_of_nonneg_right (by unfold bridgeAllowance; linarith only [hb,hc]) (by positivity))
    unfold actionLimit tiltPrice tubePrice exteriorBudget
    ring
  · refine (affineAllowance_bound (contactLimit B T K τ) hx ?_).trans
      (mul_le_mul_of_nonneg_right (by unfold bridgeAllowance; linarith only [ha,hc]) (by positivity))
    unfold contactLimit opponentCost movingPrice actionLimit tiltPrice tubePrice exteriorBudget
    ring
  refine (affineAllowance_bound (tagLimit B T K τ) hx ?_).trans
    (mul_le_mul_of_nonneg_right (by unfold bridgeAllowance; linarith only [ha,hb]) (by positivity))
  unfold tagLimit logPrice tiltPrice tubePrice exteriorBudget
  ring

end CoulombBEC
