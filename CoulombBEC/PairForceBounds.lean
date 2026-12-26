module

public import CoulombBEC.ShellForce

/-!
# Bounds for the gradient and Hessian through both transition regions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def forceBudget := bandBudget 2

theorem forceBudget_nn : 0 ≤ forceBudget := bandBudget_nn _

theorem sum_three_norm {u : Three → ℂ} {C : ℝ} (h : ∀ a, ‖u a‖ ≤ C) :
    ‖∑ a, u a‖ ≤ 3*C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (s:=univ) fun a _ ↦ h a).trans_eq ?_)
  simp [nsmul_eq_mul]

namespace CutBand
variable (h : CutBand ℓ R ε)
include h

theorem axis_estimate (hr : 0 < sep ℓ i j X) (a : Three) :
    ‖forceAxis ℓ R ε i j a X‖ ≤ forceBudget / sep ℓ i j X^2 ∧
      ∀ c : Axis N, ‖pD ℓ c (forceAxis ℓ R ε i j a) X‖ ≤ forceBudget / sep ℓ i j X^3 := by
  let x : ScalePoint N := ⟨ℓ,h.side,X,sep ℓ i j X,hr⟩
  have hg := (h.smooth i j).cplx
  have hu := ((PairWeights.green (x:=x) (i:=i) (j:=j) h rfl 2).cplx).size
  have hv : x.size 1 (forceAxis ℓ R ε i j a) ≤ forceBudget / sep ℓ i j X^2 := by
    refine (x.psize hg (i,a) 1).trans ((div_le_div_of_nonneg_right hu x.hr.le).trans_eq ?_)
    change forceBudget / sep ℓ i j X / sep ℓ i j X = _
    ring
  refine ⟨(x.val_le 1 _).trans hv,fun c ↦ ?_⟩
  refine (x.val_le 0 _).trans ((x.psize (hg.p (i,a)) c 0).trans
    ((div_le_div_of_nonneg_right hv x.hr.le).trans_eq ?_))
  change forceBudget / sep ℓ i j X^2 / sep ℓ i j X = _
  ring

theorem proj_estimate (hr : 0 < sep ℓ i j X) (p : Wave) :
    ‖forceProj ℓ R ε p i j X‖ ≤ 3*(radius ℓ p * (forceBudget / sep ℓ i j X^2)) ∧
      ∀ c : Axis N, ‖pD ℓ c (forceProj ℓ R ε p i j) X‖ ≤
        3*(radius ℓ p * (forceBudget / sep ℓ i j X^3)) := by
  have hg (a : Three) : BoxSmooth ℓ (forceAxis ℓ R ε i j a) := (h.smooth i j).cplx.p _
  have hh (a : Three) (_ : a ∈ univ) := (hg a).scale (waveCoord ℓ p a : ℂ)
  constructor
  · rw [forceProj,Finset.sum_apply]
    refine sum_three_norm fun a ↦ ?_
    rw [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (waveCoord_le _ _ _) (h.axis_estimate hr a).1 (norm_nonneg _) (radius_nonneg _ _)
  intro c
  rw [forceProj,BoxSmooth.p_sum hh h.side,Finset.sum_apply]
  refine sum_three_norm fun a ↦ ?_
  rw [(hg a).p_scale h.side,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (waveCoord_le _ _ _) ((h.axis_estimate hr a).2 c)
    (norm_nonneg _) (radius_nonneg _ _)

end CutBand

end CoulombBEC
