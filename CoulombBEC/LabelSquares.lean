module

public import CoulombBEC.SeparatedBalls

/-!
# Derivative estimates for sums of squares and sums of independent label tests
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {J : Type} {t : Finset J} {U : J → Torus N → ℝ}

theorem realDir_sum_sq (hu : ∀ j ∈ t, BoxSmooth ℓ (U j)) (hl : 0 < ℓ) (X : Torus N) :
    realDir ℓ (fun Y ↦ ∑ j ∈ t, U j Y ^2) X ≤
      4 * (∑ j ∈ t, realDir ℓ (U j) X) * (∑ j ∈ t, U j X^2) := by
  have h (j) (hj : j ∈ t) := (hu j hj).sq
  have hd (a : Axis N) : axisD ℓ a (fun Y ↦ ∑ j ∈ t, U j Y^2) X =
      2 * ∑ j ∈ t, U j X * axisD ℓ a (U j) X := by
    rw [BoxSmooth.d_finSum h hl a X,mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [← mul_assoc]
    exact ((hu j hj).varies hl a X).squares.value
  unfold realDir
  conv_rhs =>
    rw [mul_assoc,mul_comm (∑ j ∈ t, ∑ a, _)]
    rhs
    rhs
    rw [sum_comm]
  conv_rhs => rhs; rw [mul_sum]
  conv_rhs => rw [mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [hd,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (sum_mul_sq_le_sq_mul_sq t (fun j ↦ U j X) (fun j ↦ axisD ℓ a (U j) X)) (by norm_num)

theorem realDir_independent {V : Fin N → Torus N → ℝ}
    (hv : ∀ i, BoxSmooth ℓ (V i)) (hl : 0 < ℓ)
    (hd : ∀ i (a : Axis N), a.1 ≠ i → ∀ X, axisD ℓ a (V i) X = 0)
    (X : Torus N) : realDir ℓ (fun Y ↦ ∑ i, V i Y) X = ∑ i, realDir ℓ (V i) X := by
  unfold realDir
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [BoxSmooth.d_finSum (V:=V) (fun i _ ↦ hv i) hl a X,
    sum_eq_single_of_mem a.1 (mem_univ _) (fun j _ hj ↦ hd j a (Ne.symm hj) X),
    sum_eq_single_of_mem a.1 (mem_univ _) (fun j _ hj ↦ by
      rw [hd j a (Ne.symm hj) X,zero_pow (by decide)])]

end CoulombBEC
