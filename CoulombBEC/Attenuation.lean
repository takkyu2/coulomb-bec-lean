module

public import CoulombBEC.LocalSelection

/-!
# Local normalization for the intensity, with a small relative gradient cost
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {I : Type} [Fintype I] {ℓ u t : ℝ} {Z : I → Torus N → ℝ}

def suppressor (t : ℝ) (Z : I → Torus N → ℝ) (X : Torus N) :=
  1 + t * ∑ j, Z j X ^ 2

def tapWeight (u t : ℝ) (Z : I → Torus N → ℝ) (X : Torus N) :=
  Real.sqrt u * (Real.sqrt (suppressor t Z X))⁻¹

theorem suppressor_ge (ht : 0 ≤ t) (Z : I → Torus N → ℝ) (X : Torus N) :
    1 ≤ suppressor t Z X :=
  le_add_of_nonneg_right (mul_nonneg ht (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem suppressor_pos (ht : 0 ≤ t) (Z : I → Torus N → ℝ) (X : Torus N) :
    0 < suppressor t Z X := zero_lt_one.trans_le (suppressor_ge ht Z X)

theorem tapWeight_smooth (ht : 0 ≤ t) (hz : ∀ j, BoxSmooth ℓ (Z j)) (u : ℝ) :
    BoxSmooth ℓ (tapWeight u t Z) := by
  have hs : BoxSmooth ℓ (suppressor t Z) :=
    (BoxSmooth.const ℓ 1).add ((BoxSmooth.const ℓ t).mul
      (BoxSmooth.finSum (s:=univ) (fun j _ ↦ (hz j).sq)))
  exact (BoxSmooth.const ℓ (Real.sqrt u)).mul ((hs.sqrt (suppressor_pos ht Z)).inv
    (fun X ↦ (Real.sqrt_pos.mpr (suppressor_pos ht Z X)).ne'))

theorem tapWeight_sq (hu : 0 ≤ u) (ht : 0 ≤ t) (Z : I → Torus N → ℝ) (X : Torus N) :
    tapWeight u t Z X ^ 2 = u / suppressor t Z X := by
  rw [tapWeight,mul_pow,inv_pow,Real.sq_sqrt hu,Real.sq_sqrt (suppressor_pos ht _ _).le,
    div_eq_mul_inv]

theorem tapWeight_d (hl : 0 < ℓ) (ht : 0 ≤ t) (hz : ∀ j, BoxSmooth ℓ (Z j))
    (u : ℝ) (x : Axis N) (X : Torus N) :
    axisD ℓ x (tapWeight u t Z) X =
      -tapWeight u t Z X * t * (∑ j, Z j X * axisD ℓ x (Z j) X) / suppressor t Z X := by
  have hp := suppressor_pos ht Z X
  have he : Varies ℓ x X (suppressor t Z)
      (2*t*∑ j, Z j X * axisD ℓ x (Z j) X) := by
    have h := (Varies.fixed 1).plus ((Varies.fixed t).times
      (Varies.total fun j ↦ ((hz j).varies hl x X).squares))
    simp only [zero_mul,zero_add,mul_assoc,← mul_sum] at h
    rw [mul_assoc,mul_left_comm]
    exact h
  have hs := ((Varies.fixed (Real.sqrt u)).times
    ((he.root hp).recip (Real.sqrt_pos.mpr hp))).value
  unfold tapWeight
  rw [hs,Real.sq_sqrt hp.le]
  ring

theorem tapWeight_cost (hl : 0 < ℓ) (ht : 0 ≤ t) (hz : ∀ j, BoxSmooth ℓ (Z j))
    (u : ℝ) (X : Torus N) :
    realDir ℓ (tapWeight u t Z) X ≤
      t * (∑ j, realDir ℓ (Z j) X) * tapWeight u t Z X ^2 := by
  unfold realDir
  conv_rhs => rw [sum_comm,mul_sum,sum_mul]
  refine sum_le_sum fun x _ ↦ ?_
  let a := tapWeight u t Z X
  let s := suppressor t Z X
  have hp : 0 < s := suppressor_pos ht _ _
  have hs : 1 ≤ s := suppressor_ge ht _ _
  have he : t^2 * (∑ j, Z j X^2) ≤ t * s^2 := by
    have hh : t * (∑ j, Z j X^2) ≤ s := le_add_of_nonneg_left zero_le_one
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh.trans (le_self_pow₀ hs (by decide))) ht
  let d := fun j ↦ axisD ℓ x (Z j) X
  have hn : 0 ≤ ∑ j, d j^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [tapWeight_d hl ht hz,div_pow,mul_pow,mul_pow,neg_sq,div_le_iff₀ (sq_pos_of_pos hp)]
  have hx := mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ (fun j ↦ Z j X) d)
    (show 0 ≤ a^2*t^2 by positivity)
  change a^2*t^2 * (∑ j, Z j X * d j)^2 ≤ t * (∑ j, d j^2) * a^2 * s^2
  linarith only [hx,mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg a) hn)]

end CoulombBEC
