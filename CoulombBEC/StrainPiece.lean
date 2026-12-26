module

public import CoulombBEC.StrainNorm

/-!
# Estimate a single summand with its scaled derivative weight
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {x : ScalePoint N} {V : VectorWave N} {u : Axis N → ℝ}

namespace VectorWeights

variable (h : VectorWeights x V u) {f : Amp N} (A : WaveFrame x.side f)
include h

theorem row_bound (a c j k : Axis N) :
    let v := vectorJet x.hl V h.smooth
    ‖A.strainRow j k (v.dd a c k) (v.ddd a c k) x.pos‖ ≤
      dyadWeight x V a c k * (2*‖A.H j k x.pos‖ + ‖A.D j x.pos‖ / x.r) := by
  let v := vectorJet x.hl V h.smooth
  have hv : ‖v.dd a c k x.pos‖ ≤ dyadWeight x V a c k := x.val_le _ _
  refine (A.row_norm x.pos j k).trans ((add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv zero_le_two) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (h.curvature a c k) (norm_nonneg _))).trans_eq ?_)
  ring

theorem log_bound (a c k : Axis N) :
    let v := vectorJet x.hl V h.smooth
    ‖A.strainLog c k (v.dd c k a) x.pos + A.strainLog k c (v.dd c k a) x.pos‖ ≤
      dyadWeight x V c k a * (2*‖ratioProd A.val (A.D c) (A.D k) x.pos‖) := by
  let v := vectorJet x.hl V h.smooth
  have hv : ‖v.dd c k a x.pos‖ ≤ dyadWeight x V c k a := x.val_le _ _
  refine (norm_add_le _ _).trans ?_
  simp only [WaveFrame.strainLog,Pi.mul_apply,norm_mul,ratioProd_swap A.val (A.D k) (A.D c)]
  rw [← two_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

theorem estimate (a c k : Axis N) :
    WeightedEstimate (A.strainPiece (vectorJet x.hl V h.smooth) a c k x.pos)
      (strainWeight x V a c k) (strainWeight x V a c k * (16*A.strainSquare x.r x.pos c k)) := by
  have hn := h.strain.nn a c k
  refine (WeightedEstimate.of_bound (L := A.strainSize x.r x.pos c k) hn ?_).mono le_rfl
    (mul_le_mul_of_nonneg_left (A.strain_size_sq _ _ _ _) hn)
  rw [WaveFrame.strainPiece,Pi.sub_apply,Pi.add_apply,Pi.add_apply]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (h.row_bound A a c c k) (h.row_bound A c a c k))) (h.log_bound A a c k)).trans ?_)
  have he := A.hessian_entry x.pos c k
  have hw := h.margins.nn c k a
  have hm := add_nonneg (h.margins.nn a c k) (h.margins.nn c a k)
  have hr := x.hr
  unfold WaveFrame.strainSize
  have he' := add_le_add he (le_refl (‖A.D c x.pos‖ / x.r))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' hn)
  have hpos : 0 ≤ 2*‖A.H c k x.pos‖ + ‖A.D c x.pos‖/x.r := by positivity
  unfold strainWeight
  linear_combination
    2*(dyadWeight x V a c k + dyadWeight x V c a k) *
      norm_nonneg (ratioProd A.val (A.D c) (A.D k) x.pos) +
    dyadWeight x V c k a * hpos

end VectorWeights

end CoulombBEC
