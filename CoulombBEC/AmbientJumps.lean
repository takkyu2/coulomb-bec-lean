module

public import CoulombBEC.AmbientRows

/-!
# Uniform loss for one label interacting with all the others
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

open Curve

variable {b : Box} {τ D T : ℝ} {m : ℕ} {P Q : Curve b D m}
  {s t : Finset (Fin b.N)} {j : PathGrid b τ} {o u : j.Point}

variable {I S U : Finset (Fin b.N)} {L : ℝ} {C : Fin b.N → ℝ}

def degreeCost (T L : ℝ) := (3+2*T)^2 * (L+2)

theorem degreeCost_nn (T : ℝ) (hl : 0 ≤ L) : 0 ≤ degreeCost T L := by
  unfold degreeCost
  positivity

namespace AmbientRows

variable (h : j.AmbientRows I o u L)

include h

theorem degree (_ht : 0 < T) (x : j.Vertex) :
    (∑ k ∈ I, j.touch T x (o k)) ≤ degreeCost T L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.rays (.inl rfl) x) (sq_nonneg (3+2*T)))
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases he : j.within (2+2*T) x (o i)
  · have hv := radius_nn b.side_pos (j.gap x (o i))
    rw [touch,flag,ite_eq_left he,rayWeight,← mul_div_assoc,mul_one,
      one_le_div (by positivity)]
    apply pow_le_pow_left₀ (by positivity)
    unfold within at he
    linarith only [he]
  rw [touch,flag,ite_eq_right he]
  exact mul_nonneg (sq_nonneg _) (rayWeight_nn ..)

theorem jumpOut (ht : 0 < T) (x : j.Vertex) :
    (∑ k ∈ I, j.jumpPrice T x (o k) (u k)) ≤ 2*diffPrice T * (L+2) := by
  have hp := (diffPrice_pos ht).le
  have ha := mul_le_mul_of_nonneg_left (h.rays (.inl rfl) x) hp
  have hb := mul_le_mul_of_nonneg_left (h.rays (.inr rfl) x) hp
  have he (k) (_ : k ∈ I) : j.jumpPrice T x (o k) (u k) ≤
      diffPrice T * rayWeight b.side (j.gap x (o k)) +
      diffPrice T * rayWeight b.side (j.gap x (u k)) :=
    mul_le_of_le_one_left (add_nonneg (mul_nonneg hp (rayWeight_nn ..))
      (mul_nonneg hp (rayWeight_nn ..))) (flag_le _)
  have hu := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hu
  linarith only [hu,ha,hb]

theorem jumpIn (ht : 0 < T) (x y : j.Vertex) :
    (∑ k ∈ I, j.jumpPrice T (o k) x y) ≤ 2*diffPrice T * (L+2) := by
  have hp := (diffPrice_pos ht).le
  have ha := mul_le_mul_of_nonneg_left (h.rays (.inl rfl) x) hp
  have hb := mul_le_mul_of_nonneg_left (h.rays (.inl rfl) y) hp
  have he (k) (_ : k ∈ I) : j.jumpPrice T (o k) x y ≤
      diffPrice T * rayWeight b.side (j.gap x (o k)) +
      diffPrice T * rayWeight b.side (j.gap y (o k)) := by
    unfold jumpPrice
    refine (mul_le_of_le_one_left (add_nonneg (mul_nonneg hp (rayWeight_nn ..))
      (mul_nonneg hp (rayWeight_nn ..))) (flag_le _)).trans_eq ?_
    simp only [rayWeight]
    rw [gap_flip j (o k) x,gap_flip j (o k) y]
  have hu := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hu
  linarith only [hu,ha,hb]

end AmbientRows

end PathGrid

end CoulombBEC
