module

public import CoulombBEC.VectorWeights

/-!
# The second-commutator integrand uses only relative Hessians and diagonal fourth powers
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {x : ScalePoint N} {V : VectorWave N} {u : Axis N → ℝ}

theorem cross_ratio_bound (f g h : ℂ) :
    2*‖g/f*h‖ ≤ ‖g/f*g‖ + ‖h/f*h‖ := by
  simp only [norm_mul,norm_inv,div_eq_mul_inv]
  have hp := inv_nonneg.mpr (norm_nonneg f)
  linear_combination ‖f‖⁻¹ * sq_nonneg (‖g‖ - ‖h‖)

namespace WaveFrame
variable {f : Amp N} {ℓ : ℝ} (A : WaveFrame ℓ f)

def relativeEntry (X : Torus N) (c k : Axis N) :=
  ‖relativeGrad A.val (A.D c) (A.D k) (A.H c k) X‖

def diagonalEntry (X : Torus N) (c : Axis N) :=
  ‖ratioProd A.val (A.D c) (A.D c) X‖

def strainSize (r : ℝ) (X : Torus N) (c k : Axis N) :=
  2 * A.relativeEntry X c k + 2 * A.diagonalEntry X c + 2 * A.diagonalEntry X k +
    ‖A.D c X‖/r

def strainSquare (r : ℝ) (X : Torus N) (c k : Axis N) :=
  A.relativeEntry X c k ^ 2 + A.diagonalEntry X c ^ 2 + A.diagonalEntry X k ^ 2 +
    ‖A.D c X‖^2 / r^2

theorem strain_size_sq (r : ℝ) (X : Torus N) (c k : Axis N) :
    A.strainSize r X c k ^ 2 ≤ 16 * A.strainSquare r X c k := by
  unfold strainSize strainSquare
  rw [← div_pow]
  generalize A.relativeEntry X c k = a
  generalize A.diagonalEntry X c = b
  generalize A.diagonalEntry X k = d
  generalize ‖A.D c X‖/r = w
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-d),sq_nonneg (a-w/2),sq_nonneg (b-d),
    sq_nonneg (b-w/2),sq_nonneg (d-w/2),sq_nonneg w]

theorem hessian_entry (X : Torus N) (c k : Axis N) :
    2*‖A.H c k X‖ + 2*‖ratioProd A.val (A.D c) (A.D k) X‖ ≤
      2*A.relativeEntry X c k + 2*A.diagonalEntry X c + 2*A.diagonalEntry X k := by
  have he := norm_sub_norm_le (A.H c k X) (ratioProd A.val (A.D k) (A.D c) X)
  rw [ratioProd_swap A.val (A.D c) (A.D k)]
  unfold relativeEntry diagonalEntry relativeGrad ratioProd at *
  linarith [cross_ratio_bound (A.val X) (A.D k X) (A.D c X)]

theorem row_norm {Z T : FieldFn N} (X : Torus N) (c k : Axis N) :
    ‖A.strainRow c k Z T X‖ ≤ 2*‖Z X‖*‖A.H c k X‖ + ‖T X‖*‖A.D c X‖ := by
  rw [strainRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.mul_apply]
  refine (norm_add_le _ _).trans_eq ?_
  simp [mul_assoc]

end WaveFrame

end CoulombBEC
