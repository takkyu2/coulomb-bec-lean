module

public import CoulombBEC.CombinedResidual

/-!
# Fixed box domination at separations comparable to the inner cutoff
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

theorem incident_nn {N : ℕ} {g : Site → ℝ} (hg : ∀ z, 0 ≤ g z) (i : Fin N) (X : Torus N) :
    0 ≤ incident g i X := sum_nonneg fun _ _ ↦ hg _

theorem incident_collision {N : ℕ} (ℓ : ℝ) (i : Fin N) (X : Torus N) :
    incident (ballKernel ℓ (ℓ/4) 0) i X ≤ collisionWeight ℓ X := by
  refine le_add_of_nonneg_of_le zero_le_one ?_
  exact single_le_sum (f := fun k ↦ incident (ballKernel ℓ (ℓ/4) 0) k X)
    (fun k _ ↦ incident_nn (ballKernel_nn _ _ _) k X) (mem_univ i)

theorem shortScale_nn (b : Box) (p : Wave) : 0 ≤ shortScale (energy b.side p) := by
  rw [shortScale,energy,sqrt_sq (radius_nonneg _ _),stressUnit]
  exact mul_nonneg (edgeCost_nn _ _) (by positivity)

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem pair_tame (hp : p ≠ 0) (hn : i ≠ j) (hr : 0 < sep b.side i j X) (a : Three) :
    ‖pairDefect b R R ε p i j a X‖ ≤ outerCost * stressScale b p *
      ballKernel b.side (b.side/4) 0 (relativeSite i j X) := by
  by_cases hx : sep b.side i j X ≤ R
  · have hy : sep b.side i j X ≤ b.side/4 := by linarith [h.strict,b.side_pos]
    rw [ballKernel,ballPower,← sep,Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr,hy⟩),pow_zero,
      one_div,← div_eq_mul_inv]
    exact h.pair_outer h hp hn hr hx a
  rw [h.pair_far hn (not_le.mp hx),norm_zero]
  exact mul_nonneg (mul_nonneg outerCost_nn (stressScale_nn _ _)) (ballKernel_nn _ _ _ _)

theorem short_dom (hp : p ≠ 0) (hX : Clearance b.side 0 X) (a : Axis b.N) :
    ‖shortResidual b R p ε a X‖ ≤ outerCost * stressScale b p * collisionWeight b.side X +
      shortScale (energy b.side p) * shortRow b R a.1 X := by
  rw [shortResidual]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (incident_collision b.side a.1 X) (mul_nonneg outerCost_nn (stressScale_nn _ _))))
    rw [incident,mul_sum]
    refine sum_le_sum fun j hj ↦ h.pair_tame hp (ne_of_mem_erase hj).symm ?_ _
    simpa using hX _ _ (ne_of_mem_erase hj).symm
  refine (h.remote_bound hp a X).trans ((mul_le_mul_of_nonneg_right (short_scale_flow b p)
    (remoteRow_nn _ _ _ _)).trans ?_)
  rw [div_mul_eq_mul_div,shortRow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ b.density_pos.le
  refine mul_le_mul_of_nonneg_left ?_ (shortScale_nn _ _)
  have hs : 0 ≤ spillRow b R a.1 X := sum_nonneg fun _ _ ↦ (spill_bounds _ _ _ _ _).1
  linarith only [hs,incident_nn (ballKernel_nn b.side R 1) a.1 X,
    incident_nn (annKernel_nn b.side (R/4) R) a.1 X]

end SmallBand

end CoulombBEC
