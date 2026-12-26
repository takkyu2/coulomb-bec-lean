module

public import CoulombBEC.ClosedTail
public import CoulombBEC.CollisionSource

/-!
# The exact collision functional of a physical ball, with its zero mode removed
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ z : Amp b.N} {R : ℝ} {S : Set (Amp b.N)}

def shortCoefficient (ℓ R : ℝ) (q : Wave) :=
  ℓ^3 * (∫ y : Site, waveFn (-q) y * (centeredCore ℓ R y : ℂ)).re

theorem shortCoefficient_eq {ℓ : ℝ} (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (q : Wave) :
    shortCoefficient ℓ R q = green ℓ q * (1 - smoothFactor ℓ R q) := by
  rw [shortCoefficient,centeredCore_wave hl hr hs,Complex.ofReal_re,
    mul_div_cancel₀ _ (pow_ne_zero _ hl.ne')]
  rfl

def radialTransfer (b : Box) (R : ℝ) (p : Wave) (ψ z : Amp b.N) (q : Wave) :=
  shortCoefficient b.side R q / (4*b.N) *
    (4 * (pairs z (stressOperator b.side p ψ) q - pairs ψ (stressOperator b.side (-p) z) q) +
      gap b ψ z * forceProduct b.side p q ψ z)

def radialSource (b : Box) (R : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  ∑' q, radialTransfer b R p ψ z q

def radialTerm (b : Box) (R : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  radialSource b R p ψ z ^ 2 / gap b ψ z / (gap b ψ z + peak b.side p)^2

def radialSum (b : Box) (R : ℝ) (p : Wave) (ψ : Amp b.N) (S : Set (Amp b.N)) :=
  ∑' i : S, radialTerm b R p ψ i.val

theorem radialTransfer_sum (hf : Regular b.side ψ) (hz : Regular b.side z)
    (hr : 0 < R) (hs : R < b.side/2) (p : Wave) :
    HasSum (radialTransfer b R p ψ z)
      (4 * (potentialBracket b p ψ z + kineticBracket b.side p ψ z) - tailResolved b R p ψ z +
        gap b ψ z * (forceForm b p ψ z - dot z (densityMode p ψ) - tailDifference b R p ψ z)) := by
  have ha := transferBracket_sum hf hz p
  have hb := forceForm_sum hf hz.domain p
  have hc := ((ha.sub (smooth_summable ha.summable hr b.side).hasSum).mul_left 4).add
    ((hb.sub (smooth_summable hb.summable hr b.side).hasSum).mul_left (gap b ψ z))
  have he : HasSum (radialTransfer b R p ψ z)
      (4 * (potentialBracket b p ψ z - ∑' q, smoothFactor b.side R q * transferBracket b p ψ z q) +
        gap b ψ z * (forceForm b p ψ z - ∑' q, smoothFactor b.side R q *
          (green b.side q * forceProduct b.side p q ψ z / (4*b.N)))) := by
    refine hc.congr_fun fun q ↦ ?_
    simp only [radialTransfer,shortCoefficient_eq b.side_pos hr hs,transferBracket]
    ring
  convert he using 1
  unfold tailResolved tailDifference
  ring

theorem Ground.radial_line (h : Ground b ψ) (hc : Family b S) (hr : 0 < R)
    (hs : R < b.side/2) (p : Wave) (i : S) :
    tailResolved b R p ψ i.val + radialSource b R p ψ i.val =
      gap b ψ i.val * ((gap b ψ i.val^2 - peak b.side p^2) *
        dot i.val (densityMode p ψ) - tailDifference b R p ψ i.val) := by
  rw [radialSource,(radialTransfer_sum h.eigen.regular (hc.eigen i).regular hr hs p).tsum_eq,
    h.acceleration_line hc p i]
  have he := h.stress_identity (hc.eigen i) p
  unfold gap
  linear_combination -he

end CoulombBEC
