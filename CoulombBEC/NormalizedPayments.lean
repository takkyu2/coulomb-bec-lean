module

public import CoulombBEC.CorrectionCaps

/-!
# Explicit normalized contributions of the three marked error terms
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

namespace Bill

variable [Fintype A] {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}
    {c d : Tags N A} {a : Twins N A} {f : Family N A → ℝ}
    (B : Bill R u v M f c a d)
include B

variable {p e : ℝ}

theorem single_scaled (hp : 1/2 ≤ p) (he : invoice u f d ≤ e) :
    square (p⁻¹ • single u v (mark f c)) ≤ 4*M*e := by
  have hm := B.clamp.positive
  rw [square_scale,mul_assoc]
  exact mul_le_mul (inverse_bounds hp).1
    (B.single_bound.trans (mul_le_mul_of_nonneg_left he hm)) (square_nn _) (by norm_num)

theorem double_scaled (hp : 1/2 ≤ p) (he : invoice u f d ≤ e) :
    square ((p^2)⁻¹ • double u v (marks f a)) ≤ 32*M^3*e := by
  have hm := B.clamp.positive
  rw [square_scale]
  exact (mul_le_mul (inverse_bounds hp).2.2
    (B.double_bound.trans (mul_le_mul_of_nonneg_left he (by positivity)))
    (square_nn _) (by norm_num)).trans_eq (by ring)

theorem pair_scaled (hp : 1/2 ≤ p) (he : invoice u f d ≤ e)
    {D J ε : ℝ} (hd : 0 ≤ D) (hε : 0 < ε) (hj : jump u v f ≤ J)
    (ha : deposited u f a ≤ M*(32*D+2*e)) :
    bracket f ((p^2)⁻¹ • double u v (marks f a)) ≤
      128*M*D + (8*M+8*ε⁻¹*M)*e + 16*ε*M*J := by
  have hm := B.clamp.positive
  have hh := (invoice_nn B.clamp.start B.positive f).trans he
  have hk : 0 ≤ J := le_trans (show 0 ≤ jump u v f from
    Finset.expect_nonneg fun Y _ ↦ Finset.expect_nonneg fun z _ ↦
      mul_nonneg (toll_nn B.clamp.start B.clamp.finish Y z) (sq_nonneg _)) hj
  have hb := (B.pair_bound hε).trans (add_le_add ha (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by positivity)) hε.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity))
      (by positivity))))
  rw [bracket_scale]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (p^2)⁻¹)).trans
    ((mul_le_mul_of_nonneg_right (inverse_bounds hp).2.1 (by positivity)).trans_eq (by ring))

end Bill

end Turn

end CoulombBEC
