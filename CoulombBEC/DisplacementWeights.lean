module

public import CoulombBEC.DisplacementShape

/-!
# Sharp powers of wave number and separation for both profiles
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {N : ℕ} {x : ScalePoint N} {ℓ R δ ε σ : ℝ} {p : Wave} {i j : Fin N} {X : Torus N}

def driftBudget (n : ℕ) := (2^n:ℝ)^3 * 9 * coordinateBudget n^3 * bandBudget n

def curlBudget (n : ℕ) := (2^n:ℝ)^4 * 6 * coordinateBudget n^2 * bandBudget n^3

theorem driftBudget_nn (n : ℕ) : 0 ≤ driftBudget n := by
  have := coordinateBudget_nn n
  have := bandBudget_nn n
  unfold driftBudget
  positivity

theorem curlBudget_nn (n : ℕ) : 0 ≤ curlBudget n := by
  have := bandBudget_nn n
  unfold curlBudget
  positivity

namespace PairWeights

theorem drift (hc : CutBand x.side δ ε) (hr : x.r = sep x.side i j x.pos)
    (hx : x.r < x.side/8) (p : Wave) (a : Three) (n : ℕ) :
    PairWeights x i j n (driftProfile x.side δ ε p i j a)
      (driftBudget n * energy x.side p * x.r^2) := by
  have hu := argument hr hx p n
  have hh := x.hr
  refine (((coord hr hx a n).mul (hu.mul hu)).mul (green hc hr n)).relax (le_of_eq ?_)
  unfold driftBudget energy
  field_simp
  ring

theorem turn (hr : x.r = sep x.side i j x.pos) (hx : x.r < x.side/8) (p : Wave)
    (a c : Three) (n : ℕ) :
    PairWeights x i j n (turnProfile x.side p i j a c)
      (2*radius x.side p*(coordinateBudget n*x.r)) := by
  have hf := coord hr hx a n
  have hg := coord hr hx c n
  refine ((hg.scale (waveCoord x.side p a)).add (hf.scale (-waveCoord x.side p c))).relax ?_
  rw [norm_neg,Real.norm_eq_abs,Real.norm_eq_abs,← add_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add (waveCoord_le _ _ _) (waveCoord_le _ _ _)).trans_eq
    (two_mul _).symm) hf.nn

theorem curl (hc : CutBand x.side R ε) (hr : x.r = sep x.side i j x.pos)
    (hx : x.r < x.side/8) (p : Wave) (a c : Three) (n : ℕ) :
    PairWeights x i j n (curlProfile x.side R ε p i j a c)
      (curlBudget n * energy x.side p / x.r) := by
  have hg := green hc hr n
  have hp := x.hr
  refine (((turn hr hx p a c n).mul (argument hr hx p n)).mul
    ((hg.mul hg).mul hg)).relax (le_of_eq ?_)
  unfold curlBudget energy
  field_simp
  ring

end PairWeights

end CoulombBEC
