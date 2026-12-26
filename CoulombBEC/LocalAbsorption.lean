module

public import CoulombBEC.LocalMean
public import CoulombBEC.StepComparison

/-!
# Comparing a weighted ball mass with the absorption seen from a particle
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant
variable {i j : Fin b.N} {X : Torus b.N}
variable {f : J → ℝ} {κ : ℝ}
variable {h : J → ℝ} {r C : ℝ}

theorem mean_upper (m : SpatialRule b s a μ) (hh : ∀ z, h z ≤ 1) (x : Site) :
    spatialMean b.side a μ h 18 x ≤ outerVolume := by
  refine le_trans (sum_le_sum (s:=univ) ?_) (m.high (R:=18) (by norm_num) x)
  intro y _
  exact mul_le_of_le_one_right (mul_nonneg (m.pos y).le (reached_nn ..)) (hh y)

theorem mean_orbit (m : SpatialRule b s a μ) (hh : ∀ z, 0 ≤ h z)
    (he : MeanAt b.side a μ h 26 farMean) (X : Torus b.N) (i : Fin b.N) :
    spatialMean b.side a μ h 18 (site X i) ≤
      farMean * tapValue (unitOrbit b a μ X) h i := by
  rw [tapValue,← one_mul (spatialMean ..),← m.orbit_mass X i,sum_mul,mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  by_cases hy : unitOrbit b a μ X i y = 0
  · simp [hy]
  have hm : spatialMean b.side a μ h 18 (site X i) ≤ spatialMean b.side a μ h 26 (a y) := by
    refine sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (reached_mono ?_) (m.pos z).le) (hh z)
    intro hz
    have ht := siteRadius_sub b.side_pos (a y) (a z) (site X i)
    rw [radius_flip _ (a y) (site X i),radius_flip _ (a z) (site X i)] at ht
    linarith only [ht,hz,m.orbit_near hy]
  rw [mul_left_comm farMean]
  exact mul_le_mul_of_nonneg_left (hm.trans (he y)) (sq_nonneg _)

variable [DecidableEq J] {A : Fin b.N → ℝ} {D : Fin b.N → J → ℝ}

theorem mean_local (m : SpatialRule b s a μ) (k : LightWalk b R κ)
    (hf : ∀ y, f y ≤ b.density * μ y) (n : TapNet (links b a μ κ) f A D) :
    MeanAt b.side a μ (nodeValue (links b a μ κ) f A D) 26 farMean := by
  refine MeanAt.extend ?_ m (fun z ↦ (n.strict z).1.le)
  intro y
  exact n.near linkScale_pos y _ (m.step_comp k hf y)

end CoulombBEC
