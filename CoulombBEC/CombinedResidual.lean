module

public import CoulombBEC.EdgeEstimate
public import CoulombBEC.SpectatorResidual
public import CoulombBEC.FieldCap

/-!
# Bounding the sum of endpoint and spectator corrections
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def shortResidual (b : Box) (R : ℝ) (p : Wave) (ε : ℝ) : VectorWave b.N :=
  fun a X ↦ (∑ j ∈ univ.erase a.1, pairDefect b R R ε p a.1 j a.2 X) -
    remoteCompression b R ε p a X

def shortRow (b : Box) (R : ℝ) (k : Fin b.N) (X : Torus b.N) :=
  (incident (ballKernel b.side R 1) k X + incident (annKernel b.side (R/4) R) k X +
    2*spillRow b R k X + incident (tailSlice b.side R) k X) / b.density

def stressUnit (t : ℝ) := t / (8*π)

def shortScale (t : ℝ) := edgeCost (√t) * stressUnit t

theorem short_scale (b : Box) (p : Wave) :
    shortScale (energy b.side p) / b.density =
      edgeCost (radius b.side p) * stressScale b p := by
  rw [shortScale,energy,sqrt_sq (radius_nonneg _ _),stressScale,energy,stressUnit,pairFactor]
  ring

theorem short_scale_flow (b : Box) (p : Wave) :
    flowScale b p ≤ shortScale (energy b.side p) / b.density := by
  rw [short_scale,flowScale,show 6 * (flowConstant * pairFactor b * energy b.side p) =
      (6*flowConstant) * stressScale b p by unfold stressScale; ring]
  refine mul_le_mul_of_nonneg_right ?_ (stressScale_nn _ _)
  unfold edgeCost outerCost
  have hr := mul_nonneg innerCost_nn (radius_nonneg b.side p)
  linarith [flowConstant_pos,rawCost_nn]

theorem remoteRow_nn (b : Box) (R : ℝ) (i : Fin b.N) (X : Torus b.N) :
    0 ≤ spillRow b R i X + incident (tailSlice b.side R) i X :=
  add_nonneg (sum_nonneg fun _ _ ↦ (spill_bounds _ _ _ _ _).1)
    (sum_nonneg fun _ _ ↦ tailSlice_nn _ _ _)

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem short_expression (a : Axis b.N) (X : Torus b.N) :
    shortResidual b R p ε a X =
      (pairFactor b:ℂ) * ∑ j ∈ univ.erase a.1, rawTurn b.side R ε p a.1 j a.2 X -
        pD b.side a (closeJet b R ε p h).scalar X := by
  rw [h.compress_split,shortResidual]
  simp only [pairDefect,sum_add_distrib,sum_sub_distrib,← mul_sum,Prod.mk.eta,sub_add_eq_sub_sub]

theorem short_bound (hp : p ≠ 0) (hX : Clearance b.side ε X) (a : Axis b.N) :
    ‖shortResidual b R p ε a X‖ ≤ shortScale (energy b.side p) * shortRow b R a.1 X := by
  rw [shortResidual]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (sum_le_sum
    fun _ hj ↦ h.pair_cost hp hX (ne_of_mem_erase hj).symm a.2))
    ((h.remote_bound hp a X).trans (mul_le_mul_of_nonneg_right (short_scale_flow b p)
      (remoteRow_nn _ _ _ _)))).trans_eq ?_)
  simp only [edgeWeight,← mul_sum,sum_add_distrib,shortRow,incident,spillRow]
  rw [← short_scale]
  ring

end SmallBand

end CoulombBEC
