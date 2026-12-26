module

public import CoulombBEC.ExponentialTest

/-!
# Exponential bounds for simultaneous low occupation of arbitrary test regions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {W Y : Torus N → ℝ} {b : Box} {U : Site → ℝ}
    {ψ : Amp b.N} {F : FieldFn b.N} {H : Torus b.N → ℝ}
variable {v : Torus N → ℝ} {V : Torus b.N → ℝ}

theorem BoxSmooth.dir_reflect (hv : BoxSmooth ℓ v) (hl : 0 < ℓ) (r : ℝ) (X : Torus N) :
    realDir ℓ ((fun _ ↦ r) - v) X = realDir ℓ v X := by
  simp only [realDir,(BoxSmooth.const ℓ r).d_sub hv hl,Pi.sub_apply,axisD_const,
    Pi.zero_apply,zero_sub,neg_sq]

theorem Ground.shortage_test (h : Ground b ψ) (hF : RealWave F ψ)
    (hu : SiteKernel b U (green b.side))
    (hv : BoxSmooth b.side V) {A B C r : ℝ}
    (hd : ∀ X, realDir b.side V X ≤ C * V X) (hp : 0 < B+C) (hr : (B+C)*r ≤ A)
    (hw : TestFloor b.side (form b.side ψ)
      (pairPotential b U - fun X ↦ A - B * V X))
    {s : Set (Torus b.N)} (hs : MeasurableSet s) (hs' : ∀ X ∈ s, 2 * V X ≤ r) :
    (∫ X in s, ‖F X‖^2) ≤ Real.exp (-r) := by
  have ht := (BoxSmooth.const b.side r).sub hv
  refine exp_gain_tail hF.lp (ht.cont b.side_pos) ?_ hs fun X hx ↦ ?_
  · refine h.exp_gain hF hu (H:=fun X ↦ A - B * V X)
      (continuous_const.sub (continuous_const.mul (hv.cont b.side_pos))) hw ht hp (fun X ↦ ?_)
    rw [hv.dir_reflect b.side_pos,Pi.sub_apply]
    linarith only [hd X,hr]
  · rw [Pi.sub_apply]
    linarith only [hs' X hx]

end CoulombBEC
