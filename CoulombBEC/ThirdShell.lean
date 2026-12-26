module

public import CoulombBEC.HessianScale
public import CoulombBEC.TurnSupport

/-!
# Third derivative of a Coulomb band with both inner and outer transition regions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ R ε : ℝ} {i j k l : Fin N} {X : Torus N} {p : Wave}

namespace CutBand
variable (h : CutBand ℓ R ε)
include h

theorem third_estimate (hr : 0 < sep ℓ i j X) (c a : Three) (b : Axis N) :
    ‖pD ℓ b (bandHessian ℓ R ε i j c a) X‖ ≤ bandBudget 3 / sep ℓ i j X^4 := by
  let x : ScalePoint N := ⟨ℓ,h.side,X,sep ℓ i j X,hr⟩
  have hg := (h.smooth i j).cplx
  have hu := ((PairWeights.green (x:=x) (i:=i) (j:=j) h rfl 3).cplx).size
  have hv := (x.psize hg (i,c) 2).trans (div_le_div_of_nonneg_right hu x.hr.le)
  have hw := (x.psize (hg.p (i,c)) (i,a) 1).trans (div_le_div_of_nonneg_right hv x.hr.le)
  refine (x.val_le 0 _).trans ((x.psize ((hg.p (i,c)).p (i,a)) b 0).trans
    ((div_le_div_of_nonneg_right hw x.hr.le).trans_eq ?_))
  change bandBudget 3 / sep ℓ i j X / sep ℓ i j X / sep ℓ i j X / sep ℓ i j X = _
  ring

theorem third_off (hx : sep ℓ i j X < ε/2) (c a : Three) (b : Axis N) :
    pD ℓ b (bandHessian ℓ R ε i j c a) X = 0 :=
  (pD_off (pD_off (h.axis_off (fun h' ↦ hx.not_ge h'.1) c) ℓ (i,a)) ℓ b).eq_of_nhds

end CutBand

end CoulombBEC
