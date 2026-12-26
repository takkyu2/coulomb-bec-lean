module

public import CoulombBEC.MaskFloor
public import CoulombBEC.ShortageTest

/-!
# Budget for a position tilt with a spatially varying density penalty
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {W Y Z : Torus N → ℝ}
variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {V : Torus b.N → ℝ}
    {w : Site → ℝ} {A C G L r s K : ℝ}

theorem TestFloor.average_le (h : TestFloor ℓ E W) (g : TestFloor ℓ E Y)
    (hl : 0 < ℓ) (hz : Integrable Z volume) (he : ∀ᵐ X, W X + Y X ≤ 2 * Z X) :
    TestFloor ℓ E Z := by
  refine ⟨hz,fun B hb ↦ ?_⟩
  have hc : Continuous (fun X ↦ ‖B X‖^2) := (hb.cont hl).norm.pow 2
  have hi := integral_mono_ae ((int_times_cont h.1 hc).add (int_times_cont g.1 hc))
    ((int_times_cont hz hc).const_mul 2)
    (he.mono fun X hx ↦ show W X*‖B X‖^2 + Y X*‖B X‖^2 ≤ 2 * (Z X*‖B X‖^2) by
      rw [← add_mul,← mul_assoc]; exact mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  rw [integral_add' (int_times_cont h.1 hc) (int_times_cont g.1 hc),integral_const_mul] at hi
  change expect B W + expect B Y ≤ 2*expect B Z at hi
  linarith only [h.2 B hb,g.2 B hb,hi]

theorem Ground.tilt_budget (h : Ground b ψ) (hF : RealWave F ψ)
    (hs : 0 < s) (ht : s < 1) (hg : innerGain s) (hl : 40 < b.side/2) (hd : 1 ≤ b.density)
    (hw : RegularMask b K w) (hp : 0 ≤ C+2*G) (ha : 0 < A)
    (hv : BoxSmooth b.side V) (he : ∀ X, realDir b.side V X ≤ G * siteTally w X)
    (htest : TestFloor b.side (form b.side ψ) (pairPotential b (greenKernel b.side 1) -
      fun X ↦ A*V X - C * siteTally w X - L))
    (hb : L + tallyFee s K (C+2*G) * b.density * physicalMass b.side w ≤ A*r) :
    expect F (fun X ↦ Real.exp (V X-r)^2) ≤ 1 := by
  have hu := green_kernel (b:=b) zero_lt_one (by linarith only [hl])
  have hc := hv.sub (BoxSmooth.const b.side r)
  let T := V - fun _ ↦ r
  let H := fun X ↦ realDir b.side T X + A/2*T X
  have hH : Continuous H := (hc.real_cont b.side_pos).add
    (continuous_const.mul (hc.cont b.side_pos))
  refine h.exp_gain hF hu hH ?_ hc (half_pos ha) (fun _ ↦ le_rfl)
  refine htest.average_le (h.bottom.tally_floor hs ht hl hd hg hw hp) b.side_pos
    (hu.integrable.sub (cont_int hH)) (ae_of_all _ fun X ↦ ?_)
  have hm : realDir b.side T X = realDir b.side V X := by
    simp only [T,realDir,hv.d_sub (BoxSmooth.const b.side r) b.side_pos,Pi.sub_apply,
      axisD_const,Pi.zero_apply,sub_zero]
  simp only [H,hm,Pi.sub_apply]
  change _ + _ ≤ 2 * (_ - (realDir b.side V X + A/2*(V X-r)))
  linarith only [hb,he X]

end CoulombBEC
