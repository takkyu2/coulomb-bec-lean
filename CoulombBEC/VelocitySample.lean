module

public import CoulombBEC.OppositeVelocity
public import CoulombBEC.HessianDifference

/-!
# Sampling the difference of the two Hessian entries carried by an active bond
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {k l : Fin b.N} {e : Fin b.N × Fin b.N}

def shieldSpeed (b : Box) (R : ℝ) (X : Torus b.N) (i : Fin b.N) :=
  (∑ j, shield b.side R (relativeSite i j X)) / b.density

def smoothCharge (d R t : ℝ) := 3/2 * (motionCoeff d t * R^2) * (differenceBudget * R)

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem pair_sample (hp : p ≠ 0) (he : e ∈ nearSet b.side (ε/2) R X) (a : Axis b.N)
    (c : Three) :
    ‖flowPart b R ε p e.1 e.2 c X * (farHessian b.side R c a.2 (relativeSite a.1 e.1 X) -
      farHessian b.side R c a.2 (relativeSite a.1 e.2 X))‖ ≤
      (flowScale b p * R^2 * (differenceBudget * R)) * shield b.side R (relativeSite a.1 e.1 X) := by
  have hy : ‖liftPair b.side e.2 e.1 X‖ ≤ R := by
    rw [liftPair,lift_norm b.side_pos]
    change sep b.side e.2 e.1 X ≤ R
    rw [sep_swap]
    exact (nearSet_family _ _ _ _ e he).2
  have hg := hessian_difference h.pos h.strict.le (relativeSite a.1 e.1 X) hy c a.2
  rw [liftPair,lift_shift b.side_pos,show relativeSite a.1 e.1 X - relativeSite e.2 e.1 X =
    relativeSite a.1 e.2 X by unfold relativeSite; abel,norm_sub_rev] at hg
  rw [norm_mul,mul_assoc _ (differenceBudget*R)]
  exact mul_le_mul (h.part_bound hp he c) hg (norm_nonneg _)
    (mul_nonneg (flowScale_pos b hp).le (sq_nonneg R))

theorem smooth_entry (hp : p ≠ 0) (X : Torus b.N) (a : Axis b.N) :
    ‖(closeJet b R ε p h).smoothAction R a X‖ ≤
      smoothCharge b.density R (energy b.side p) * shieldSpeed b R X a.1 := by
  let G (c j) := farHessian b.side R c a.2 (relativeSite a.1 j X)
  let W (j) := shield b.side R (relativeSite a.1 j X)
  let L := flowScale b p * R^2 * (differenceBudget * R)
  have hb (c) : ‖∑ j, (closeJet b R ε p h).val (j,c) X * G c j‖ ≤ L * ∑ j, W j := by
    rw [h.test_velocity]
    have hr := h.pos
    have ht := flowScale_pos b hp
    have hd := differenceBudget_nn
    have hf := nearSet_family b.side (ε/2) R X
    refine (norm_sum_le _ _).trans ((sum_le_sum fun e he ↦ h.pair_sample hp he a c).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.sum_roots (u:=W) fun _ ↦ shield_nn _ _ _)
      (by positivity)
  rw [StrainJet.smoothAction,norm_mul,factor_norm,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_three_norm hb)
    (by have := b.density_pos; positivity : 0 ≤ 1 / (2*b.density))).trans_eq ?_
  unfold L smoothCharge shieldSpeed W
  rw [flow_scale]
  ring

end SmallBand

end CoulombBEC
