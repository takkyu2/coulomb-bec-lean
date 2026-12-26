module

public import CoulombBEC.DiagonalForce
public import CoulombBEC.NearForceBudget

/-!
# Pointwise estimates of the sampled force and Hessian terms
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {ψ : Amp b.N} {F : FieldFn b.N} {u : Wave → ℝ}

def linkCharge (d R t : ℝ) := (3 * (motionCoeff d t * 1536 * R))^2
def diagCharge (d R t : ℝ) := 3 * (motionCoeff d t * 1536 * R^2)^2

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem linking_bound (hp : p ≠ 0) (X : Torus b.N) (U : VectorWave b.N) :
    vectorPower ((closeJet b R ε p h).linking U) X ≤
      linkCharge b.density R (energy b.side p) * vectorPower U X := by
  let v := closeJet b R ε p h
  let w (c a) := ‖v.d a c X‖ + 2*‖v.d c a X‖
  let L := flowScale b p * 1536 * R
  have hf := flowScale_pos b hp
  have hr := h.pos
  have hw (c a) : 0 ≤ w c a := by unfold w; positivity
  have ht (a) : ∑ c, w c a ≤ 3*L := by
    simp only [w,sum_add_distrib,← mul_sum]
    have hi : ∑ c, ‖v.d a c X‖ ≤ L := h.local_pairs.row hf.le hr.le X a
    have hj : ∑ c, ‖v.d c a X‖ ≤ L := h.local_pairs.col hf.le hr.le X a
    linarith only [hi,hj]
  have hu (c) (_ : c ∈ univ) : ∑ a, w c a ≤ 3*L := by
    simp only [w,sum_add_distrib,← mul_sum]
    have hi : ∑ a, ‖v.d a c X‖ ≤ L := h.local_pairs.col hf.le hr.le X c
    have hj : ∑ a, ‖v.d c a X‖ ≤ L := h.local_pairs.row hf.le hr.le X c
    linarith only [hi,hj]
  simp only [vectorPower,StrainJet.link_sum,linkCharge,← flow_scale]
  refine (matrix_square (w:=w) (f:=fun c ↦ ‖U c X‖) (fun _ _ _ ↦ hw _ _)
    (by unfold L; positivity) ?_ ht hu).trans_eq (by unfold L; ring)
  intro c _ a
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [StrainJet.link]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_ofNat])

theorem diagonal_bound (hp : p ≠ 0) (X : Torus b.N) :
    vectorPower ((closeJet b R ε p h).diagonalAction R) X ≤
      diagCharge b.density R (energy b.side p) * diagonalPower b R X := by
  let L := flowScale b p * 1536 * R^2
  let v := closeJet b R ε p h
  have hf := flowScale_pos b hp
  rw [diagonalPower,mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  have he (c : Three) (_ : c ∈ univ) :
      WeightedEstimate (v.val (a.1,c) X * farDiagonal b R a c X)
        L (L * ‖farDiagonal b R a c X‖^2) := by
    refine WeightedEstimate.of_bound (by unfold L; positivity) ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.local_pairs.value hf.le X (a.1,c)) (norm_nonneg _)
  have ht := WeightedEstimate.sum he
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at ht
  refine (ht.square (by unfold L; have := h.pos; positivity)).trans_eq ?_
  unfold L
  rw [diagCharge,← flow_scale]
  push_cast
  ring

end SmallBand

end CoulombBEC
