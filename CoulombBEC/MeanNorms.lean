module

public import CoulombBEC.PopulationCut

/-!
# Order, convexity and the cost of a discarded set of samples
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {f g U : A → ℝ} {D : ℝ}

theorem rms_order (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f x ≤ g x) : rms f ≤ rms g := by
  apply sqrt_le_sqrt
  exact expect_le_expect fun x _ ↦ pow_le_pow_left₀ (hf x) (he x) _

theorem rms_dom (h : ∀ x, |f x| ≤ g x) : rms f ≤ rms g := by
  apply sqrt_le_sqrt
  exact expect_le_expect fun x _ ↦ by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f x)) (h x) 2

theorem rms_mean {I : Type} [Fintype I] [Nonempty I]
    {G : I → A → ℝ} (hd : 0 ≤ D) (h : ∀ i, rms (G i) ≤ D) :
    rms (fun x ↦ 𝔼 i, G i x) ≤ D := by
  apply rms_of_square hd
  apply (expect_le_expect (s:=univ) (fun x _ ↦ mean_sq_le (fun i ↦ G i x))).trans
  rw [Finset.expect_comm]
  apply expect_le univ_nonempty
  intro i _
  rw [← rms_sq]
  exact pow_le_pow_left₀ (rms_nn _) (h i) _

omit [Fintype A] in
theorem lost (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f x ≤ g x) (U : A → ℝ) (x : A) :
    max (g x^2 - U x) 0 ≤ max (f x^2-U x) 0 + 2*g x*(g x-f x) := by
  apply max_le
  · linarith only [le_max_left (f x^2-U x) (0:ℝ),sq_nonneg (g x-f x)]
  exact add_nonneg (le_max_right _ _) (mul_nonneg
    (mul_nonneg zero_le_two ((hf x).trans (he x))) (sub_nonneg.mpr (he x)))

end Turn

end CoulombBEC
