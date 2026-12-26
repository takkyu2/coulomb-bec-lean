module

public import CoulombBEC.Rms

/-!
# Total variation errors tested against bounded observables on the discrete space
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [Fintype A] {f g u H : A → ℝ} {C ε : ℝ}

theorem rms_add_bound (f g : A → ℝ) : rms f ≤ rms (f-g) + rms g := by
  simpa only [sub_add_cancel] using rms_add (f-g) g

theorem rms_test (f g : A → ℝ) (hc : 0 ≤ C) (hh : ∀ x, |H x| ≤ C) :
    |𝔼 x, f x * g x * H x| ≤ rms f * (C * rms g) := by
  have he (x : A) : f x * g x * H x = f x * (H x * g x) := by ring
  simp_rw [he]
  exact (rms_cs _ _).trans (mul_le_mul_of_nonneg_left (rms_mul_bound _ hh hc) (rms_nn _))

theorem rms_error_test (hu : rms u = 1) (he : ε ≤ 1)
    (hf : rms (f-u) ≤ 10*ε) (hg : rms (g-u) ≤ 10*ε)
    (hc : 0 ≤ C) (hh : ∀ x, |H x| ≤ C) :
    |(𝔼 x, f x * g x * H x) - (𝔼 x, u x^2 * H x)| ≤ 120 * ε * C := by
  have ha := rms_test (f-u) g hc hh
  have hb := rms_test (g-u) u hc hh
  have hgu := rms_add_bound g u
  rw [hu] at hb hgu
  have h1 : 0 ≤ 10*ε := (rms_nn _).trans hg
  rw [← Finset.expect_sub_distrib]
  have ht (x) : f x * g x * H x - u x^2 * H x =
      (f-u) x * g x * H x + (g-u) x * u x * H x := by
    simp only [Pi.sub_apply]
    ring
  simp_rw [ht,expect_add_distrib]
  refine (abs_add_le ..).trans ((add_le_add ha hb).trans ?_)
  have hz : rms g ≤ 11 := by linarith
  refine (add_le_add (mul_le_mul hf (mul_le_mul_of_nonneg_left hz hc)
    (mul_nonneg hc (rms_nn _)) h1) (mul_le_mul_of_nonneg_right hg
      (mul_nonneg hc zero_le_one))).trans_eq ?_
  ring

end CoulombBEC
