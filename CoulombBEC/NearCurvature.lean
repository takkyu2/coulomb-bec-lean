module

public import CoulombBEC.NearForceLink

/-!
# Contraction of the Hessian with the relative velocity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {k l : Fin b.N} {e : Fin b.N × Fin b.N}

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem curvature_edge (hp : p ≠ 0) (hx : Clearance b.side 0 X) (a : Axis b.N)
    (hn : a.1 ≠ j) :
    ‖∑ c : Three, ((closeJet b R ε p h).val (a.1,c) X - (closeJet b R ε p h).val (j,c) X) *
      pD b.side a (forceAxis b.side R ε a.1 j c) X‖ ≤
      (3 * 3072 * flowScale b p * forceBudget) *
        ballKernel b.side R 1 (relativeSite a.1 j X) := by
  have hl := flowScale_pos b hp
  refine (sum_three_norm (C := (3072*flowScale b p) *
    (forceBudget * ballKernel b.side R 1 (relativeSite a.1 j X))) ?_).trans_eq (by ring)
  intro c
  have hj := h.value_scaled hp X hn.symm c
  rw [sep_swap b.side a.1 j X] at hj
  refine product_gain ?_ (by positivity) (h.incident_hessian (hx.positive hn) c a)
  exact (norm_sub_le _ _).trans ((add_le_add (h.value_scaled hp X hn c) hj).trans_eq (by ring))

theorem near_curvature (hp : p ≠ 0) (hx : Clearance b.side 0 X) (a : Axis b.N) :
    ‖(closeJet b R ε p h).curvature (shortForce b R ε) a X‖ ≤
      (3 * 3072 * incidentScale b.density (energy b.side p)) * incidentSpeed b R X a.1 := by
  have hg := h.bonds b.N
  change ‖(closeJet b R ε p h).curvature (bondForce (pairFactor b) (forceAxis b.side R ε)) a X‖ ≤ _
  rw [hg.curvature,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pairFactor_pos b).le]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun _ hj ↦ h.curvature_edge hp hx a (ne_of_mem_erase hj).symm))
      (pairFactor_pos b).le).trans_eq ?_
  rw [← mul_sum,flow_scale]
  unfold incidentSpeed incidentScale pairFactor incident
  ring

end SmallBand

end CoulombBEC
