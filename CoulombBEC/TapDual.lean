module

public import CoulombBEC.TapYoung

/-!
# Pairing the perturbation with an arbitrary quotient test
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J : Type} [Fintype I] [Fintype J] {P : J → J → ℝ}
    {a : I → ℝ} {r : I → J → ℝ} {f h g v : J → ℝ}
variable {a' : I → ℝ} {r' : I → J → ℝ} {B : ℝ}

def tapWork (a a' : I → ℝ) (r r' : I → J → ℝ) (h : J → ℝ) :=
  ∑ i, ((a' i^2 + a i^2 * ∑ y, r' i y^2) * tapValue r h i + a i^2 * tapValue r' h i)

theorem tapWork_dual (hr : ∀ i, ∑ z, r i z^2 = 1) (hh : ∀ y, 0 ≤ h y)
    (ht : ∀ i, 0 < tapValue r h i) (hp : 0 < B)
    (hb : ∀ i y, r i y ≠ 0 → tapValue r h i ≤ B * h y)
    (a a' : I → ℝ) (r' : I → J → ℝ) (w : J → ℝ) :
    -4 * ∑ y, tapForce a a' r r' h y * w y ≤
      (∑ y, intake a r y * h y * w y^2) + 64*B*tapWork a a' r r' h := by
  let cost (i : I) (y : J) := jointShift a a' r r' i y ^2 * tapValue r h i +
    (a i * r i y)^2 * tapValue r' h i
  have hs (i : I) : ∑ y, cost i y ≤
      2 * ((a' i^2 + a i^2 * ∑ y, r' i y^2) * tapValue r h i + a i^2 * tapValue r' h i) := by
    have hn : 0 ≤ tapValue r' h i := sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (hh _)
    simp only [cost,sum_add_distrib,← sum_mul,mul_pow,← mul_sum,hr,mul_one]
    linarith only [mul_le_mul_of_nonneg_right (jointShift_sq hr a a' r' i) (ht i).le,
      mul_nonneg (sq_nonneg (a i)) hn]
  have ht' : (∑ y, ∑ i, cost i y) ≤ 2*tapWork a a' r r' h := by
    rw [sum_comm,tapWork,mul_sum]
    exact sum_le_sum fun i _ ↦ hs i
  calc
    _ ≤ (∑ y, intake a r y * h y * w y^2) + 32*B*(∑ y, ∑ i, cost i y) := by
      simp only [tapForce,intake,sum_mul,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun y _ ↦ sum_le_sum fun i _ ↦ ?_
      exact force_cross hp (ht i) (fun hn ↦ hb i y (right_ne_zero_of_mul hn))
        (tapShift_sq hh r r' i)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht' hp.le]

end CoulombBEC
