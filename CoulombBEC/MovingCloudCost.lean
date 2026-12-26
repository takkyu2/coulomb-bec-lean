module

public import CoulombBEC.MovingCloud

/-!
# Coordinate costs of the split relocation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {J : Type} [Fintype J] {ℓ L : ℝ}
    {M : Torus N → ℝ} {R Q : Torus N → J → ℝ} {x : Axis N} {X : Torus N}

theorem choice_prod_cost {m d : ℝ} {r r' : J → ℝ} (he : ∑ y, r y^2 = 1) :
    (∑ y, (d * r y + m * r' y)^2) ≤ 2*d^2 + 2*m^2*∑ y, r' y^2 := by
  have hh (y) : (d*r y + m*r' y)^2 ≤ 2*d^2*r y^2 + 2*m^2*r' y^2 := by
    linarith only [sq_nonneg (d*r y - m*r' y)]
  simpa only [sum_add_distrib,← mul_sum,he,mul_one] using sum_le_sum (s:=univ) fun y _ ↦ hh y

theorem choice_coordinate {d : ℝ} {r' q' : J → ℝ}
    (hm : Varies ℓ x X M d)
    (hr : ∀ y, Varies ℓ x X (fun Y ↦ R Y y) (r' y))
    (hq : ∀ y, Varies ℓ x X (fun Y ↦ Q Y y) (q' y))
    (hp : moveFactor L * M X ^ 2 ≤ 1/2)
    (hb : ∑ y, R X y^2 = 1) (hc : ∑ y, Q X y^2 = 1) :
    (∑ j, (axisD ℓ x (moveChoice L M R Q j) X)^2) ≤
      3 * moveFactor L * d^2 + 2 * L^2 * (M X^2 * ∑ y, r' y^2) +
        2 * (M X^2 * ∑ y, q' y^2) := by
  have hl (y) : axisD ℓ x (moveChoice L M R Q (some (.inl y))) X =
      L * (d * R X y + M X * r' y) := by
    simpa only [moveChoice,zero_mul,zero_add] using
      ((Varies.fixed L).times (hm.times (hr y))).value
  have hs (y) : axisD ℓ x (moveChoice L M R Q (some (.inr y))) X =
      d * Q X y + M X * q' y := (hm.times (hq y)).value
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [hl,hs,mul_pow,← mul_sum]
  have ha := stay_choice_cost (R:=R) (Q:=Q) hm hp
  unfold moveFactor at ha ⊢
  linarith only [ha, mul_le_mul_of_nonneg_left
    (choice_prod_cost (m:=M X) (d:=d) (r':=r') hb) (sq_nonneg L),
    choice_prod_cost (m:=M X) (d:=d) (r':=q') hc]

end CoulombBEC
