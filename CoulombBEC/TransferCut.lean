module

public import CoulombBEC.TransferMass

/-!
# Row and column bounds with a cutoff at the two observation sites
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v : A → ℝ} {K M : ℝ} {Y : Family N A}

omit [Fintype A] in
theorem toll_nn (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) (Y : Family N A) (p : Move N A) :
    0 ≤ toll u v Y p := mul_nonneg (hv _) (hu _)

omit [Fintype A] in
theorem crowd_nn (hv : ∀ a, 0 ≤ v a) (Y : Family N A) :
    0 ≤ crowd v Y := Finset.expect_nonneg fun _ _ ↦ hv _

omit [Fintype A] in
theorem limited_nn (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) (M : ℝ)
    (Y : Family N A) (p : Move N A) :
    0 ≤ limited u v M Y p := mul_nonneg
  (mul_nonneg (flag_nn _) (toll_nn hu hv Y p)) (flag_nn _)

theorem total_le (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) (hm : 0 ≤ M)
    (hk : (𝔼 a, u a) ≤ K) (Y : Family N A) :
    total (limited u v M) Y ≤ M*K := by
  unfold total limited
  have ha := Finset.expect_nonneg (s:=univ) (f:=u) (fun _ _ ↦ hu _)
  by_cases hh : crowd v Y ≤ M
  · simp only [flag_yes hh,one_mul]
    refine le_trans (b:=total (toll u v) Y) ?_ ?_
    · exact expect_le_expect fun p _ ↦ mul_le_of_le_one_right (toll_nn hu hv Y p) (flag_le _)
    rw [total_toll]
    exact mul_le_mul hh hk ha hm
  simp [flag_no hh]
  exact mul_nonneg hm (ha.trans hk)

structure Controlled (T : Kernel N A) (D : ℝ) : Prop where
  nn : ∀ Y p, 0 ≤ T Y p
  row : ∀ Y, total T Y ≤ D
  col : ∀ Y, total (flip T) Y ≤ D

theorem limited_control (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) (hm : 0 ≤ M)
    (h₁ : (𝔼 a, u a) ≤ K) (h₂ : (𝔼 a, v a) ≤ K) :
    Controlled (N:=N) (limited u v M) (M*K) where
  nn := limited_nn hu hv M
  row := total_le hu hv hm h₁
  col Y := by rw [reverse_limit]; exact total_le hv hu hm h₂ Y

end Turn

end CoulombBEC
