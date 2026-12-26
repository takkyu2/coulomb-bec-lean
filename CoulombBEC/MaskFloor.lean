module

public import CoulombBEC.PackingEstimate

/-!
# Arbitrary strength bounds on weighted counts from a smooth mask
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

/-- The scale K controls local comparison on a unit ball and the physical
gradient of the square root. There is no lower bound on the mask. -/
structure RegularMask (b : Box) (K : ℝ) (w : Site → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  half : ∀ z, w z ≤ 1/2
  cont : Continuous w
  compare : ComparableWeight b.side K w
  smooth : ∀ i : Fin b.N, BoxSmooth b.side (maskAt w i)
  slope : ∀ (i : Fin b.N) X, realDir b.side (maskAt w i) X ≤ K * w (site X i)
  valid : 0 ≤ K

variable {b : Box} {s E K L : ℝ} {w : Site → ℝ}

theorem RegularMask.bill (h : RegularMask b K w) (X : Torus b.N) :
    maskBill b.side closeFee (maskAt w) X ≤ (3*K+closeFee) * siteTally w X := by
  rw [siteTally,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hh : maskAt w i X ^2 = w (site X i) := Real.sq_sqrt (h.nonneg _)
  rw [hh]
  linarith only [h.slope i X]

def tallyFee (s K L : ℝ) := packingFee s K (L + (3*K+closeFee))

theorem tallyFee_nn (hs : 0 < s) (hk : 0 ≤ K) (hl : 0 ≤ L) : 0 ≤ tallyFee s K L := by
  have := closeFee_pos
  have := cloudHeight_pos (half_pos hs)
  unfold tallyFee packingFee
  positivity

theorem Bottom.tally_floor (h : Bottom b E) (hs : 0 < s) (ht : s < 1)
    (hl : 40 < b.side/2) (hd : 1 ≤ b.density) (hg : innerGain s)
    (hw : RegularMask b K w) (hp : 0 ≤ L) :
    TestFloor b.side E (pairPotential b (greenKernel b.side 1) -
      fun X ↦ L * siteTally w X - tallyFee s K L * b.density * physicalMass b.side w) := by
  refine h.close_floor hs ht hl hg hw.smooth (fun i X ↦ ?_)
    ((continuous_const.mul (tally_cont hw.cont)).sub continuous_const) fun X ↦ ?_
  · rw [maskAt,Real.sq_sqrt (hw.nonneg _)]
    exact hw.half _
  have ha := hw.valid
  have hb := closeFee_pos
  have hh := count_packing hs ht (by linarith only [hl] : 1 ≤ b.side) hd ha
    (show 0 ≤ L+(3*K+closeFee) by positivity) hw.compare hw.nonneg hw.cont X
  unfold tallyFee
  linarith only [hh,hw.bill X]

end CoulombBEC
