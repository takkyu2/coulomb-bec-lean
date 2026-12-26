module

public import CoulombBEC.ParticleSampling
public import CoulombBEC.BondCurvature

/-!
# The smooth Hessian acts through differences, including the diagonal self-cancellation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {ψ : Amp b.N} {F : FieldFn b.N} {u : Wave → ℝ}

namespace StrainJet
variable (v : StrainJet b.side b.N)

def diagonalAction (R : ℝ) (a : Axis b.N) (X : Torus b.N) :=
  ∑ c : Three, v.val (a.1,c) X * farDiagonal b R a c X

def smoothAction (R : ℝ) (a : Axis b.N) (X : Torus b.N) :=
  (↑(1 / (2*b.density)):ℂ) * ∑ j, ∑ c : Three, v.val (j,c) X *
    farHessian b.side R c a.2 (relativeSite a.1 j X)

theorem curvature_decomp (hr : 0 < R) :
    v.curvature (farForce b R) = v.diagonalAction R - v.smoothAction R := by
  funext a X
  have hg := smoothBond_valid (N:=b.N) b.side_pos hr
  let H (j c) := farHessian b.side R c a.2 (relativeSite a.1 j X)
  let u (j) := ∑ c : Three, (v.val (a.1,c) X - v.val (j,c) X) * H j c
  have he : v.curvature (farForce b R) a X = (↑(1 / (2*b.density)):ℂ) * ∑ j, u j := by
    rw [farForce,hg.curvature,← sum_erase_add _ u (mem_univ a.1),
      show u a.1 = 0 by simp [u],add_zero]
    congr 1
    refine sum_congr rfl fun j hj ↦ sum_congr rfl fun c _ ↦ ?_
    have ht := smoothBond_hessian b.side_pos hr (ne_of_mem_erase hj).symm c a.2 X
    simpa only [Prod.mk.eta] using congrArg (fun z : ℂ ↦ (v.val (a.1,c) X - v.val (j,c) X)*z) ht
  have hd : v.diagonalAction R a X =
      (↑(1 / (2*b.density)):ℂ) * ∑ j, ∑ c : Three, v.val (a.1,c) X * H j c := by
    simp only [diagonalAction,farDiagonal,siteField,sampleSeries,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun c _ ↦ ?_
    exact mul_left_comm _ _ _
  rw [he,Pi.sub_apply,Pi.sub_apply,hd,smoothAction,← mul_sub,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [u,sub_mul,sum_sub_distrib,H]

theorem link_triangle (F : VectorWave b.N) (a : Axis b.N) (X : Torus b.N) :
    ‖v.linking F a X‖ ≤ ∑ c, (‖v.d a c X‖ + 2*‖v.d c a X‖) * ‖F c X‖ := by
  rw [v.link_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
  rw [norm_mul,link]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans_eq (by
    rw [norm_mul,Complex.norm_ofNat])) (norm_nonneg _)

end StrainJet

end CoulombBEC
