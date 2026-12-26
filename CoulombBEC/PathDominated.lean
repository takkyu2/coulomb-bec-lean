module

public import CoulombBEC.PathKernel
public import CoulombBEC.PathEnds

/-!
# Integrability and removal of the collision cap at fixed time mesh
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {n : ℕ} {F : FieldFn b.N} {s E ρ : ℝ}

theorem capKernel_nn (b : Box) (E ρ : ℝ) (hs : 0 < s) (X : History b.N n) :
    0 ≤ cappedKernel b E s ρ X := mul_nonneg (prod_nonneg fun _ _ ↦ (exp_pos _).le)
      (prod_nonneg fun _ _ ↦ (jointHeat_pos b.side_pos hs _).le)

theorem capKernel_major (hl : 1 < b.side/2) (E : ℝ) (hs : 0 < s) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ (X : History b.N n), cappedKernel b E s ρ X ≤ M := by
  let C := exp (s*(E+capBase b))
  let H := fun X : History b.N n ↦ historyKernel b.side s (fun _ ↦ C) X
  have hc : Continuous H := continuous_const.mul
    (continuous_finsetProd _ fun i _ ↦ (jointHeat_cont b.side_pos hs).comp
      ((continuous_apply i.succ).sub (continuous_apply i.castSucc)))
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  refine ⟨max M 0,le_max_right ..,fun r X ↦ ?_⟩
  refine le_trans ?_ (le_trans (hM (Set.mem_image_of_mem _ (Set.mem_univ X))) (le_max_left ..))
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) (fun _ _ ↦ capWeight_bdd hl E r hs _))
    (prod_nonneg fun _ _ ↦ (jointHeat_pos b.side_pos hs _).le)

theorem pointKernel_meas (hl : 1 < b.side/2) (E : ℝ) (hs : 0 < s) :
    AEStronglyMeasurable (pointKernel (n:=n) b E s) volume := by
  have hp : AEMeasurable (boltzWeight b E s) volume :=
    (aemeasurable_const.mul (aemeasurable_const.sub (point_int hl).aemeasurable)).exp
  refine AEStronglyMeasurable.mul ?_ ?_
  · exact (Finset.aemeasurable_fun_prod univ (f:=fun i : Fin n ↦
      fun X : History b.N n ↦ boltzWeight b E s (X i.castSucc.succ))
      (fun i _ ↦ hp.comp_quasiMeasurePreserving
        (time_sample b.N i.castSucc.succ).quasiMeasurePreserving)).aestronglyMeasurable
  exact (show Continuous (fun X : History b.N n ↦ ∏ i : Fin (n+1),
     jointHeat b.side s (X i.succ-X i.castSucc)) from
    continuous_finsetProd _ fun i _ ↦ (jointHeat_cont b.side_pos hs).comp
      ((continuous_apply i.succ).sub (continuous_apply i.castSucc))).aestronglyMeasurable

theorem pointDensity_int (hl : 1 < b.side/2) (E : ℝ) (hs : 0 < s)
    (hF : MemLp F 2 volume) :
    Integrable (fun X : History b.N n ↦ pointKernel b E s X * endPair F X) := by
  obtain ⟨M,_,hM⟩ := capKernel_major hl E hs n
  apply (endPair_int hF).bdd_mul (pointKernel_meas hl E hs) (c:=M)
  filter_upwards [pointKernel_le b E 1 hs] with X hx
  rw [Real.norm_eq_abs,abs_of_pos (pointKernel_pos b E hs X)]
  exact hx.trans (hM _ _)

end CoulombBEC
