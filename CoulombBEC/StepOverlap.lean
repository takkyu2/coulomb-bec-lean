module

public import CoulombBEC.SampledBalls
public import CoulombBEC.ShortLift
public import CoulombBEC.PairChart

/-!
# Lower bounds for overlaps of two sampled balls by a midpoint argument
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant

theorem site_half (hl : 0 < ℓ) (hx : siteRadius ℓ (x-y) < ℓ) :
    ∃ z, siteRadius ℓ (x-z) = siteRadius ℓ (x-y)/2 ∧
      siteRadius ℓ (y-z) = siteRadius ℓ (x-y)/2 := by
  let u := (1/2:ℝ) • siteLift ℓ (x-y)
  have he : ‖u‖ = siteRadius ℓ (x-y)/2 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<1/2),lift_norm hl]
    ring
  have hu : u + u = siteLift ℓ (x-y) := by
    unfold u
    rw [← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
  let v := shiftBy ℓ u
  have hv : v + v = x-y := by unfold v; rw [← shift_linear,hu,lift_shift hl]
  have hr : siteRadius ℓ v = siteRadius ℓ (x-y)/2 := by
    rw [← lift_norm hl]
    exact (congrArg norm (shift_lift_small hl (show ‖u‖ < ℓ/2 by linarith))).trans he
  refine ⟨y+v,?_,?_⟩
  · rw [show x-(y+v) = v by rw [← sub_sub,← hv,add_sub_cancel_right],hr]
  rw [show y-(y+v) = -v by abel,siteRadius_neg,hr]

theorem reach_overlap (m : SpatialRule b s a μ) (hr : R ≤ 16) (x y : Site) :
    innerVolume 1 * reached b.side (2*R-2) (x-y) ≤
      ∑ z, μ z * reached b.side R (x-a z) * reached b.side R (a z-y) := by
  by_cases h : siteRadius b.side (x-y) ≤ 2*R-2
  · obtain ⟨u,hx,hy⟩ := site_half b.side_pos (x:=x) (y:=y) (by linarith only [h,hr,m.large])
    rw [reached,ite_eq_left h,mul_one]
    refine (m.low zero_lt_one (by simp [sampleRadii]) u).trans (sum_le_sum fun z _ ↦ ?_)
    by_cases hz : siteRadius b.side (u-a z) ≤ 1
    · have ht := siteRadius_sub b.side_pos (a z) y u
      have hs := siteRadius_sub b.side_pos x (a z) u
      rw [radius_flip _ (a z) u] at ht hs
      have h1 : siteRadius b.side (x-a z) ≤ R := by linarith
      have h2 : siteRadius b.side (a z-y) ≤ R := by linarith
      simp [reached,hz,h1,h2]
    rw [reached,ite_eq_right hz,mul_zero]
    exact mul_nonneg (mul_nonneg (m.pos z).le (reached_nn _ _ _)) (reached_nn _ _ _)
  rw [reached,ite_eq_right h,mul_zero]
  exact sum_nonneg fun z _ ↦
    mul_nonneg (mul_nonneg (m.pos z).le (reached_nn _ _ _)) (reached_nn _ _ _)

end CoulombBEC
