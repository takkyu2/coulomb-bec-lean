module

public import CoulombBEC.SubsetRounding

/-!
# A weighted short-track test from the subset estimates, without a loss in volume
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable {I : Type} [Fintype I] [Fintype A]

theorem assess_absorb {r : A → ℝ} (hr : ∀ x, 0 ≤ r x) (U : ℝ) (f g : A → ℝ) :
    2 * (U * assess r (fun x ↦ f x * g x)) ≤
      assess r (fun x ↦ f x^2) + U^2 * assess r (fun x ↦ g x^2) := by
  simp only [assess,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun x _ ↦ ?_
  linarith only [mul_nonneg (hr x) (sq_nonneg (f x - U*g x))]

omit [Fintype I] in
theorem assess_mix (r f : A → ℝ) (ζ : A → I → ℝ) (w : I → ℝ) (s : Finset I) :
    assess r (fun x ↦ f x * ∑ i ∈ s, w i * ζ x i) =
      ∑ i ∈ s, w i * assess r (fun x ↦ f x * ζ x i) := by
  simp only [mul_sum,mul_left_comm (f _) (w _)]
  rw [assess_sum r (fun i x ↦ w i * (f x * ζ x i)) s]
  exact sum_congr rfl fun i _ ↦ assess_mul ..

theorem weighted_short {r : A → ℝ} (hr : ∀ x, 0 ≤ r x) (ζ : A → I → ℝ)
    (s : Finset I) {w : I → ℝ} {U K : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hh : ∀ i, w i ≤ U) (hz : ∀ i, i ∉ s → w i = 0)
    (hb : ∀ t ⊆ s, assess r (fun x ↦ (∑ i ∈ t, ζ x i)^2) ≤ K) :
    assess r (fun x ↦ (∑ i, w i * ζ x i)^2) ≤ U^2*K := by
  let f := fun x ↦ ∑ i, w i * ζ x i
  let H := fun i ↦ assess r (fun x ↦ f x * ζ x i)
  obtain ⟨t,ht,ha⟩ := choose_subset s hw hh hz H
  have hf : assess r (fun x ↦ f x ^ 2) = ∑ i, w i * H i := by
    simp only [sq]
    exact assess_mix r f ζ w univ
  have hg : assess r (fun x ↦ f x * ∑ i ∈ t, ζ x i) = ∑ i ∈ t, H i := by
    simp only [mul_sum]
    exact assess_sum r (fun i x ↦ f x * ζ x i) t
  have he := assess_absorb hr U f (fun x ↦ ∑ i ∈ t, ζ x i)
  rw [hg] at he
  change assess r (fun x ↦ f x^2) ≤ _
  linarith only [he,hf,ha,mul_le_mul_of_nonneg_left (hb t ht) (sq_nonneg U)]

end Turn

end CoulombBEC
