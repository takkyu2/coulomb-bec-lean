module

public import CoulombBEC.OrderedMarks

/-!
# A finite product estimate from first moments after every marked time
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I : Type} [LinearOrder I] {A : Type} [Fintype A]
    {s : Finset I} {v : A → I → ℝ} {w : A → ℝ}

theorem marks_integral (s : Finset I) (v : A → I → ℝ) (w : A → ℝ) :
    (∑ i ∈ s, 𝔼 x, w x * marked s (v x) i) =
      (∑ i ∈ s, 𝔼 x, w x * v x i) +
      ∑ j ∈ s, ∑ i ∈ s with j < i, 𝔼 x, (w x * marked s (v x) j) * v x i := by
  have hh (x) := congrArg (w x * ·) (mark_pairs s (v x))
  simp only [mul_add,mul_sum,← mul_assoc] at hh
  have he : (𝔼 x, ∑ i ∈ s, w x * marked s (v x) i) =
      𝔼 x, ((∑ i ∈ s, w x * v x i) +
        (∑ j ∈ s, ∑ i ∈ s with j < i, (w x * marked s (v x) j) * v x i)) :=
    expect_congr rfl (fun x _ ↦ hh x)
  simp only [expect_add_distrib,avg_part] at he
  exact he

theorem product_moment
    (h₀ : (∑ i ∈ s, 𝔼 x, w x * v x i) ≤ (𝔼 x, w x)/2)
    (h₁ : ∀ j ∈ s, (∑ i ∈ s with j < i, 𝔼 x, (w x * marked s (v x) j) * v x i) ≤
      (𝔼 x, w x * marked s (v x) j) / 2) :
    (𝔼 x, w x * ∏ i ∈ s, (1+v x i)) ≤ 2 * 𝔼 x, w x := by
  have hc := sum_le_sum h₁
  rw [← sum_div] at hc
  simp only [prod_marks,mul_add,mul_one,mul_sum,expect_add_distrib,avg_part]
  linarith only [h₀,hc,marks_integral s v w]

end CoulombBEC
