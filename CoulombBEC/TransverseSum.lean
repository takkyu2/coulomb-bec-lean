module

public import CoulombBEC.SampledLine

/-!
# The mixed derivative, one tagged jump, and a pair of tagged jumps
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Curve

variable {b : Box} {D : ℝ} {m : ℕ} {α : Type} {P Q : Curve b D m}
  {s t : Finset α} {x y : α → Site}

def tubeCross (D : ℝ) := 4 * (tubeFactor D)^3

theorem tubeCross_pos (hd : 1 ≤ D) : 0 < tubeCross D := by
  have := tubeFactor_ge hd
  unfold tubeCross
  positivity

namespace Samples

variable (h : P.Together Q)

include h in
theorem rows (A : P.Samples s x) (B : Q.Samples t y) {p : ℕ} (hp : 1 ≤ p) (hu : p ≤ 2)
    {i : α} (hi : i ∈ s) :
    (∑ k ∈ t, decay (p+1) (spatial b (x i) (y k))) ≤
      tubeCross D * decay p (P.sep Q (A.level i)) := by
  have he := tubeFactor_ge P.pace
  refine (decay.row_scale (f:=fun k ↦ spatial b (x i) (y k)) B.inj hp (P.sep_nn Q (A.level i))
    (A.level i) _ (zero_le_one.trans he) (fun _ _ ↦ spatial.nn ..)
    (fun _ hk ↦ A.transverse B h hi hk)).trans ?_
  rw [tubeCross,← mul_assoc,mul_comm _ (4:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ he (by omega)) (by norm_num)) (decay.pos _ (P.sep_nn Q _)).le

include h in
theorem cubic (A : P.Samples s x) (B : Q.Samples t y) :
    (∑ i ∈ s, ∑ k ∈ t, decay 3 (spatial b (x i) (y k))) ≤ tubeCross D * P.score Q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.score_cover Q A.inj A.bound)
    (tubeCross_pos P.pace).le)
  rw [mul_sum]
  exact sum_le_sum fun _ hi ↦ rows h A B (by decide) le_rfl hi

include h in
theorem quadratic (A : P.Samples s x) (B : Q.Samples t y)
    {i : α} (hi : i ∈ s) (he : P.sep Q (A.level i) = P.endGap Q) :
    (∑ k ∈ t, decay 2 (spatial b (x i) (y k))) ≤ tubeCross D * P.score Q := by
  have hh := rows h A B (p:=1) le_rfl (by decide) hi
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sum_nonneg fun a _ ↦ (decay.pos _ (P.sep_nn Q a)).le))
    (tubeCross_pos P.pace).le)

include h in
theorem linear (A : P.Samples s x) (B : Q.Samples t y)
    {i k : α} (hi : i ∈ s) (hk : k ∈ t) (he : P.sep Q (A.level i) = P.endGap Q) :
    decay 1 (spatial b (x i) (y k)) ≤ tubeCross D * P.score Q := by
  have he' := A.transverse B h hi hk
  rw [he] at he'
  have hf := tubeFactor_ge P.pace
  have hh : 1 + P.endGap Q ≤ tubeFactor D * (1+spatial b (x i) (y k)) := by
    linarith only [he',Nat.cast_nonneg (α:=ℝ) (Nat.dist (A.level i) (B.level k))]
  refine (decay.scale 1 (P.endGap_nn Q) (spatial.nn ..) hh).trans ?_
  have hg : tubeFactor D ^ 1 ≤ tubeCross D := by
    unfold tubeCross
    linarith only [pow_le_pow_right₀ hf (by decide : 1 ≤ 3),pow_nonneg (zero_le_one.trans hf) 3]
  exact mul_le_mul hg (le_add_of_nonneg_right
    (sum_nonneg fun a _ ↦ (decay.pos _ (P.sep_nn Q a)).le))
      (decay.pos _ (P.endGap_nn Q)).le (tubeCross_pos P.pace).le

end Samples

end Curve

end CoulombBEC
