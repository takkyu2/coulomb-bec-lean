module

public import CoulombBEC.InfluenceSpeed

/-!
# Weighted Cauchy estimates closed under sums of complex fields
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ι : Type*} {s : Finset ι} {u v : ℂ} {A B C D L : ℝ}

def WeightedEstimate (u : ℂ) (A B : ℝ) :=
  ∀ r : ℝ, 0 ≤ r → 2*r*‖u‖ ≤ A*r^2+B

namespace WeightedEstimate

theorem of_bound (ha : 0 ≤ A) (h : ‖u‖ ≤ A*L) : WeightedEstimate u A (A*L^2) := by
  intro r hr
  linear_combination 2*r*h + A*sq_nonneg (r-L)

theorem mono (h : WeightedEstimate u A B) (ha : A ≤ C) (hb : B ≤ D) :
    WeightedEstimate u C D := fun r hr ↦ (h r hr).trans
  (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) hb)

theorem add (h : WeightedEstimate u A B) (g : WeightedEstimate v C D) :
    WeightedEstimate (u+v) (A+C) (B+D) := by
  intro r hr
  linear_combination 2*r*norm_add_le u v + h r hr + g r hr

theorem sum {U : ι → ℂ} {W G : ι → ℝ} (h : ∀ i ∈ s, WeightedEstimate (U i) (W i) (G i)) :
    WeightedEstimate (∑ i ∈ s, U i) (∑ i ∈ s, W i) (∑ i ∈ s, G i) := by
  intro r hr
  have he := sum_le_sum fun i hi ↦ h i hi r hr
  rw [← mul_sum,sum_add_distrib,← sum_mul] at he
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans he

theorem square (h : WeightedEstimate u A B) (ha : 0 < A) : ‖u‖^2 ≤ A*B := by
  have hh := h (‖u‖/A) (by positivity)
  field_simp at hh
  linarith

end WeightedEstimate

variable {κ : Type*} [Fintype κ] {U : ι → κ → ℂ} {w : ι → κ → ℝ} {f : ι → ℝ}

theorem matrix_square (hw : ∀ i ∈ s, ∀ a, 0 ≤ w i a) (ha : 0 < A)
    (h : ∀ i ∈ s, ∀ a, ‖U i a‖ ≤ w i a * f i)
    (hc : ∀ a, ∑ i ∈ s, w i a ≤ A) (hr : ∀ i ∈ s, ∑ a, w i a ≤ B) :
    ∑ a, ‖∑ i ∈ s, U i a‖^2 ≤ A * (B * ∑ i ∈ s, f i ^ 2) := by
  have hm (a : κ) := WeightedEstimate.sum (s := s) fun i hi ↦
    WeightedEstimate.of_bound (hw i hi a) (h i hi a)
  refine (sum_le_sum (s := univ) fun a _ ↦ ((hm a).mono (hc a) le_rfl).square ha).trans ?_
  rw [← mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left (by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)) ha.le

end CoulombBEC
