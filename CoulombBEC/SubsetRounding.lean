module

public import CoulombBEC.TransferBudget

/-!
# Rounding a linear functional before estimating its second moment
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable {I : Type} [Fintype I]

theorem choose_subset (s : Finset I) {w : I → ℝ} {U : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hh : ∀ i, w i ≤ U) (hz : ∀ i, i ∉ s → w i = 0) (H : I → ℝ) :
    ∃ t ⊆ s, (∑ i, w i*H i) ≤ U * ∑ i ∈ t, H i := by
  classical
  refine ⟨s.filter (fun i ↦ 0 ≤ H i),filter_subset ..,?_⟩
  rw [mul_sum,sum_filter,← sum_subset (subset_univ s) (by
    intro i _ hi
    rw [hz i hi,zero_mul])]
  apply sum_le_sum
  intro i _
  split
  · exact mul_le_mul_of_nonneg_right (hh i) (by assumption)
  exact mul_nonpos_of_nonneg_of_nonpos (hw i) (by linarith)

variable [Fintype A]

def assess (r G : A → ℝ) := 𝔼 x, r x * G x

theorem assess_monotone {r f g : A → ℝ} (hr : ∀ x, 0 ≤ r x) (h : ∀ x, f x ≤ g x) :
    assess r f ≤ assess r g :=
  expect_le_expect fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (hr x)

omit [Fintype I] in
theorem assess_sum (r : A → ℝ) (G : I → A → ℝ) (s : Finset I) :
    assess r (fun x ↦ ∑ i ∈ s, G i x) = ∑ i ∈ s, assess r (G i) := by
  simp only [assess,mul_sum,expect_eq_sum_div_card,← sum_div]
  rw [sum_comm]

theorem assess_mul (r G : A → ℝ) (a : ℝ) :
    assess r (fun x ↦ a * G x) = a * assess r G := by
  simp only [assess,mul_left_comm _ a,← mul_expect]

end Turn

end CoulombBEC
