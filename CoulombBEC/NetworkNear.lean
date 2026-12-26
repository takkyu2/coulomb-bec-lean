module

public import CoulombBEC.AllocationCost

/-!
# Comparison of local averages using only the one-step conductances
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J : Type} [Fintype I] [Fintype J] {P : J → J → ℝ}
    {a : I → ℝ} {r : I → J → ℝ} {f h g v : J → ℝ}

def nodeScale (P : J → J → ℝ) (f : J → ℝ) (y : J) := (∑ z, P y z) + f y

namespace TapNet
variable (n : TapNet P f a r)
include n

theorem conduct_pos (y z : J) : 0 < P y z := by
  have he : 0 ≤ tapMatrix a r y z :=
    sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [he,n.reserve y z]

theorem scale_pos (y : J) : 0 < nodeScale P f y :=
  add_pos_of_pos_of_nonneg (sum_pos' (fun z _ ↦ (n.conduct_pos y z).le)
    ⟨y,mem_univ y,n.conduct_pos y y⟩) (n.source y)

variable [DecidableEq J]

theorem average (y : J) :
    ∑ z, P y z * nodeValue P f a r z ≤ 2 * nodeScale P f y * nodeValue P f a r y := by
  let h := nodeValue P f a r
  have hp : 2 * tapAction a r h y ≤ ∑ z, P y z * h z := by
    rw [← tap_matrix_eq,mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (n.reserve y z).le (n.strict z).1.le
  have he := n.imbalance y
  simp only [networkL,mul_sub,sum_sub_distrib,← sum_mul] at he
  unfold nodeScale
  unfold h at hp
  linarith only [he,hp,n.source y]

theorem near {B : ℝ} (hp : 0 < B) (y : J) (k : J → ℝ)
    (hd : ∀ z, nodeScale P f y * k z ≤ B * P y z) :
    ∑ z, k z * nodeValue P f a r z ≤ 2 * B * nodeValue P f a r y := by
  apply (mul_le_mul_iff_right₀ (n.scale_pos y)).mp
  rw [mul_sum]
  have he := sum_le_sum (s:=univ) fun z _ ↦
    mul_le_mul_of_nonneg_right (hd z) (n.strict z).1.le
  simp only [mul_assoc,← mul_sum] at he
  rw [mul_sum] at he
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (n.average y) hp.le]

theorem near_in_mean {B : ℝ} (hp : 0 < B) (i : I) (k : J → ℝ)
    (hd : ∀ y, r i y ≠ 0 → ∀ z, nodeScale P f y * k z ≤ B * P y z) :
    ∑ z, k z * nodeValue P f a r z ≤ 2 * B * tapValue r (nodeValue P f a r) i := by
  have he (y : J) : r i y ^2 * (∑ z, k z * nodeValue P f a r z) ≤
      2 * B * (r i y^2 * nodeValue P f a r y) := by
    by_cases hi : r i y = 0
    · simp [hi]
    rw [mul_left_comm (2*B)]
    exact mul_le_mul_of_nonneg_left (n.near hp y k (hd y hi)) (sq_nonneg _)
  simpa only [← sum_mul,n.mass,one_mul,← mul_sum,tapValue] using
    sum_le_sum (s:=univ) fun y _ ↦ he y

end TapNet

end CoulombBEC
