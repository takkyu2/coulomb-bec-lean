module

public import CoulombBEC.TurnField
public import CoulombBEC.PairForceBounds

/-!
# Uniform bounds on the rotational correction and the phase defect
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def turnBudget := 6 * curlBudget 1

theorem turnBudget_nn : 0 ≤ turnBudget := mul_nonneg (by norm_num) (curlBudget_nn _)

namespace SmallBand
variable (h : SmallBand ℓ R ε p)
include h

theorem phase_size (hx : sep ℓ i j X ≤ R) : sep ℓ i j X * radius ℓ p ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx (radius_nonneg _ _)).trans h.phase

theorem turn_estimate (hr : 0 < sep ℓ i j X) (hx : sep ℓ i j X ≤ R) (a c : Three) :
    ‖turnField ℓ R ε p i j a c X‖ ≤ turnBudget * energy ℓ p / sep ℓ i j X ∧
    ‖pD ℓ (i,c) (turnField ℓ R ε p i j a c) X‖ ≤ turnBudget * energy ℓ p / sep ℓ i j X^2 := by
  let x : ScalePoint N := ⟨ℓ,h.side,X,sep ℓ i j X,hr⟩
  have hv := (PairWeights.phase (x:=x) (h.phase_size hx) i j 1).mul
    (PairWeights.curl h.toCutBand rfl (hx.trans_lt h.strict) p a c 1).cplx
  have hu : x.size 1 (turnField ℓ R ε p i j a c) ≤ turnBudget * energy ℓ p / sep ℓ i j X := by
    refine hv.size.trans_eq ?_
    change (2:ℝ)^1 * (3^1 * (curlBudget 1 * energy ℓ p / sep ℓ i j X)) = _
    unfold turnBudget
    ring
  refine ⟨(x.val_le 1 _).trans hu,?_⟩
  refine (x.val_le 0 _).trans ((x.psize hv.smooth (i,c) 0).trans
    ((div_le_div_of_nonneg_right hu x.hr.le).trans_eq ?_))
  change turnBudget * energy ℓ p / sep ℓ i j X / sep ℓ i j X = _
  ring

theorem spin_estimate (hr : 0 < sep ℓ i j X) (hx : sep ℓ i j X ≤ R) (a : Three) :
    ‖(spinDot ℓ R ε p i j a X:ℂ)‖ ≤
      3 * (radius ℓ p * (turnBudget * energy ℓ p / sep ℓ i j X)) := by
  rw [spinDot,Complex.ofReal_sum]
  refine sum_three_norm fun c ↦ ?_
  have hu := (h.turn_estimate hr hx a c).1
  rw [turnField,Pi.mul_apply,norm_mul,character_norm,one_mul,complexifyField] at hu
  rw [Complex.ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (waveCoord_le _ _ _) hu (norm_nonneg _) (radius_nonneg _ _)

theorem div_estimate (hr : 0 < sep ℓ i j X) (hx : sep ℓ i j X ≤ R) (a : Three) :
    ‖turnDiv ℓ R ε p i j a X‖ ≤ 3 * (turnBudget * energy ℓ p / sep ℓ i j X^2) := by
  rw [turnDiv,Finset.sum_apply]
  exact sum_three_norm fun c ↦ (h.turn_estimate hr hx a c).2

end SmallBand

end CoulombBEC
