module

public import CoulombBEC.WeightedEstimate

/-!
# Three interchangeable free coordinates in a nonnegative derivative array
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ι : Type*} [Fintype ι] {T S : ι → ι → ι → ℝ} {u v : ι → ℝ}

structure TensorMargins (T : ι → ι → ι → ℝ) (u : ι → ℝ) : Prop where
  nn : ∀ a c k, 0 ≤ T a c k
  left : ∀ a, ∑ c, ∑ k, T a c k ≤ u a
  middle : ∀ c, ∑ a, ∑ k, T a c k ≤ u c
  right : ∀ k, ∑ a, ∑ c, T a c k ≤ u k

namespace TensorMargins

theorem add (h : TensorMargins T u) (g : TensorMargins S v) :
    TensorMargins (fun a c k ↦ T a c k + S a c k) (fun a ↦ u a + v a) := by
  refine ⟨fun a c k ↦ add_nonneg (h.nn _ _ _) (g.nn _ _ _),fun a ↦ ?_,fun c ↦ ?_,fun k ↦ ?_⟩
  · simp only [sum_add_distrib]; exact add_le_add (h.left a) (g.left a)
  · simp only [sum_add_distrib]; exact add_le_add (h.middle c) (g.middle c)
  · simp only [sum_add_distrib]; exact add_le_add (h.right k) (g.right k)

theorem swap12 (h : TensorMargins T u) : TensorMargins (fun a c k ↦ T c a k) u :=
  ⟨fun _ _ _ ↦ h.nn _ _ _,h.middle,h.left,fun k ↦ by rw [sum_comm]; exact h.right k⟩

theorem rotate (h : TensorMargins T u) : TensorMargins (fun a c k ↦ T c k a) u :=
  ⟨fun _ _ _ ↦ h.nn _ _ _,h.right,fun c ↦ by rw [sum_comm]; exact h.left c,
    fun k ↦ by rw [sum_comm]; exact h.middle k⟩

theorem contract_first (h : TensorMargins T u) (hu : ∀ i, 0 ≤ v i) :
    ∑ a, ∑ c, ∑ k, T a c k * v c ≤ ∑ c, u c * v c := by
  rw [sum_comm]
  exact sum_le_sum fun c _ ↦ by
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.middle c) (hu c)

theorem contract_second (h : TensorMargins T u) (hu : ∀ i, 0 ≤ v i) :
    ∑ a, ∑ c, ∑ k, T a c k * v k ≤ ∑ k, u k * v k := by
  simp_rw [show ∀ a, ∑ c, ∑ k, T a c k*v k = ∑ k, ∑ c, T a c k*v k from fun _ ↦ sum_comm]
  rw [sum_comm]
  exact sum_le_sum fun k _ ↦ by
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.right k) (hu k)

end TensorMargins

end CoulombBEC
