module

public import CoulombBEC.FrozenDisplacement
public import CoulombBEC.CompressionWeights

/-!
# Error of replacing the oscillatory displacement by its value at the root
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {δ R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def stressScale (b : Box) (p : Wave) := pairFactor b * energy b.side p

theorem stressScale_nn (b : Box) (p : Wave) : 0 ≤ stressScale b p :=
  mul_nonneg (pairFactor_pos b).le (energy_nonneg _ _)

def freezeCost := (2:ℝ)^4 * 3^4 * driftBudget 4 / 32

theorem freezeCost_nn : 0 ≤ freezeCost := by
  have := driftBudget_nn 4
  unfold freezeCost
  positivity

def phasePart (b : Box) (δ ε : ℝ) (p : Wave) (i j : Fin b.N) (X : Torus b.N) (c : Three) :=
  flowUnit b • (frozenError i p X * complexifyField (driftProfile b.side δ ε p i j c))

namespace SmallBand

variable (h : SmallBand b.side δ ε p)
include h

theorem phasePart_smooth (i j : Fin b.N) (X : Torus b.N) (c : Three) :
    BoxSmooth b.side (phasePart b δ ε p i j X c) :=
  ((frozen_smooth b.side i p X).mul (h.drift_smooth p i j c).cplx).scale _

theorem phasePart_size (hr : 0 < sep b.side i j X) (hs : sep b.side i j X ≤ δ) (c : Three) :
    let x := pairScale b X (i,j) hr
    x.size 4 (phasePart b δ ε p i j X c) ≤
      freezeCost * stressScale b p * radius b.side p * x.r^3 := by
  let x := pairScale b X (i,j) hr
  have he : x.r * radius x.side p ≤ 1 :=
    (mul_le_mul_of_nonneg_right hs (radius_nonneg _ _)).trans h.phase
  have ht := x.frozen_size he i 4
  have hf := frozen_smooth x.side i p X
  have hu := (PairWeights.drift (x := x) (i := i) (j := j) h.toCutBand
    rfl (hs.trans_lt h.strict) p c 4).cplx
  have hm := (x.size_mul hf hu.smooth 4).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ht hu.size (x.size_nn _ _) ((x.size_nn _ _).trans ht)) (by positivity))
  change x.size 4 (flowUnit b • (frozenError i p X *
    complexifyField (driftProfile x.side δ ε p i j c))) ≤ _
  rw [(x.weights_scale (hf.mul hu.smooth) _ _).1,norm_flowUnit]
  refine (mul_le_mul_of_nonneg_left hm (div_nonneg (pairFactor_pos b).le (by norm_num))).trans_eq ?_
  simp only [freezeCost,stressScale,pairScale,x]
  ring

theorem thaw_control (hr : 0 < sep b.side i j X) (hs : sep b.side i j X ≤ δ)
    (c : Axis b.N) :
    ‖compress b.side (opposite i j (phasePart b δ ε p i j X)) c X‖ ≤
      6*freezeCost*stressScale b p*radius b.side p/sep b.side i j X := by
  let x := pairScale b X (i,j) hr
  have hh := x.hr
  have := freezeCost_nn
  have := stressScale_nn b p
  have := radius_nonneg b.side p
  refine (compressed_opposite x i j (C := freezeCost*stressScale b p*radius b.side p*x.r^3)
    (by positivity) (h.phasePart_smooth _ _ _) (h.phasePart_size hr hs) c).trans_eq ?_
  simp only [pairScale,x]
  field_simp

end SmallBand

end CoulombBEC
