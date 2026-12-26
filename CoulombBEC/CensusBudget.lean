module

public import CoulombBEC.CensusBounds

/-!
# Absorption of a weighted local penalty in the exponential test
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {V : Torus b.N → ℝ}
    {g : Site → ℝ} {A C G L r s K B c : ℝ}

theorem censusFee_nn (hs : 0 < s) (hk : 1 ≤ K) (hb : 1 ≤ B) (hc : 0 ≤ c) :
    0 ≤ censusFee s K B c := by
  have := zero_le_one.trans hk
  have := zero_le_one.trans hb
  exact mul_nonneg (tallyFee_nn hs (paintTax_nn hk) (by positivity)) (by positivity)

theorem Ground.census_budget (h : Ground b ψ) (hF : RealWave F ψ)
    (hs : 0 < s) (ht : s < 1) (hg : innerGain s) (hl : 40 < b.side/2) (hd : 1 ≤ b.density)
    (hw : Census b.side K B g) (hp : 0 ≤ C+2*G) (ha : 0 < A)
    (hv : BoxSmooth b.side V) (he : ∀ X, realDir b.side V X ≤ G * siteTally g X)
    (htest : TestFloor b.side (form b.side ψ) (pairPotential b (greenKernel b.side 1) -
      fun X ↦ A*V X - C * siteTally g X - L))
    (hb : L + censusFee s K B (C+2*G) * b.density * physicalMass b.side g ≤ A*r) :
    expect F (fun X ↦ Real.exp (V X-r)^2) ≤ 1 := by
  have hu := green_kernel (b:=b) zero_lt_one (by linarith only [hl])
  have hc := hv.sub (BoxSmooth.const b.side r)
  let T := V - fun _ ↦ r
  let H := fun X ↦ realDir b.side T X + A/2*T X
  have hH : Continuous H := (hc.real_cont b.side_pos).add
    (continuous_const.mul (hc.cont b.side_pos))
  refine h.exp_gain hF hu hH ?_ hc (half_pos ha) (fun _ ↦ le_rfl)
  refine htest.average_le (h.bottom.census hs ht hl hd hg hw hp) b.side_pos
    (hu.integrable.sub (cont_int hH)) (ae_of_all _ fun X ↦ ?_)
  have hm : realDir b.side T X = realDir b.side V X := by
    simp only [T,realDir,hv.d_sub (BoxSmooth.const b.side r) b.side_pos,Pi.sub_apply,
      axisD_const,Pi.zero_apply,sub_zero]
  simp only [H,hm,Pi.sub_apply]
  change _ + _ ≤ 2 * (_ - (realDir b.side V X + A/2*(V X-r)))
  linarith only [hb,he X]

end CoulombBEC
