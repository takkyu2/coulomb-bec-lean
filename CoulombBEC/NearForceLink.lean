module

public import CoulombBEC.BondCurvature
public import CoulombBEC.BondStrength
public import CoulombBEC.MotionBudget

/-!
# Contraction of the differentiated velocity with the near force
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {k l : Fin b.N} {e : Fin b.N × Fin b.N}

def incidentScale (d t : ℝ) := motionCoeff d t * forceBudget / (8*π)

def incidentSpeed (b : Box) (R : ℝ) (X : Torus b.N) (i : Fin b.N) :=
  incident (ballKernel b.side R 1) i X / b.density

theorem incidentSpeed_nn (b : Box) (R : ℝ) (X : Torus b.N) (i : Fin b.N) :
    0 ≤ incidentSpeed b R X i :=
  div_nonneg (incident_nn (ballKernel_nn _ _ _) _ _) b.density_pos.le

theorem bond_weight_sum (b : Box) (R : ℝ) (X : Torus b.N) (u : Fin b.N → ℝ) :
    ∑ e ∈ pairSet b.N, ((u e.1 + u e.2) * ballKernel b.side R 1 (relativeSite e.1 e.2 X)) =
      2 * ∑ i, u i * incident (ballKernel b.side R 1) i X := by
  let f (e : Fin b.N × Fin b.N) := u e.1 * ballKernel b.side R 1 (relativeSite e.1 e.2 X)
  have he (e : Fin b.N × Fin b.N) :
      (u e.1 + u e.2) * ballKernel b.side R 1 (relativeSite e.1 e.2 X) =
        f e + f e.swap := by
    simp only [f,add_mul,Prod.fst_swap,Prod.snd_swap,ballKernel]
    rw [← sep,← sep,sep_swap b.side e.1 e.2 X]
  rw [sum_congr rfl (fun e _ ↦ he e),sum_add_distrib,pairSet_reverse,← two_mul,pairSet_sum]
  simp only [f,incident,mul_sum]

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem link_edge (hp : p ≠ 0) (hx : Clearance b.side 0 X) (a : Axis b.N)
    (he : e ∈ pairSet b.N) :
    ‖∑ c : Three, ((closeJet b R ε p h).link X a (e.1,c) -
      (closeJet b R ε p h).link X a (e.2,c)) * forceAxis b.side R ε e.1 e.2 c X‖ ≤
      (3 * 194 * flowScale b p * forceBudget) *
        ((mixing b R ε X a.1 e.1 + mixing b R ε X a.1 e.2) *
          ballKernel b.side R 1 (relativeSite e.1 e.2 X)) := by
  have hn := (mem_filter.mp he).2
  let m := mixing b R ε X a.1
  have hm (i) : 0 ≤ m i := contactMix_nn b.side_pos _ _ _ _
  have hl := flowScale_pos b hp
  refine (sum_three_norm (C := (194*flowScale b p*(m e.1 + m e.2)) *
    (forceBudget * ballKernel b.side R 1 (relativeSite e.1 e.2 X))) fun c ↦
      product_gain (h.link_difference hp X hn a c)
        (mul_nonneg (by positivity) (add_nonneg (hm _) (hm _))) (h.incident_axis (hx.positive hn) c)
        ).trans_eq ?_
  unfold m
  ring

theorem near_link (hp : p ≠ 0) (hx : Clearance b.side 0 X) (a : Axis b.N) :
    ‖(closeJet b R ε p h).linking (shortForce b R ε) a X‖ ≤
      (3 * 194 * incidentScale b.density (energy b.side p)) *
        ∑ k, mixing b R ε X a.1 k * incidentSpeed b R X k := by
  have hg := h.bonds b.N
  rw [StrainJet.link_sum]
  change ‖∑ c, (closeJet b R ε p h).link X a c * bondForce (pairFactor b) (forceAxis b.side R ε) c X‖ ≤ _
  rw [hg.paired,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg (pairFactor_pos b).le]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun _ he ↦ h.link_edge hp hx a he))
      (div_nonneg (pairFactor_pos b).le zero_le_two)).trans_eq ?_
  rw [← mul_sum,bond_weight_sum,flow_scale]
  simp only [incidentSpeed,← mul_div_assoc,← sum_div]
  unfold incidentScale pairFactor
  ring

end SmallBand

end CoulombBEC
