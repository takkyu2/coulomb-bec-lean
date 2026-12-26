module

public import CoulombBEC.TransferDomain

/-!
# Schur estimate on a sector stable under the allowed moves
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

structure Cut (R : Family N A → Prop) (u v : A → ℝ) (M : ℝ) : Prop where
  positive : 0 ≤ M
  start : ∀ x, 0 ≤ u x
  finish : ∀ x, 0 ≤ v x
  source : (𝔼 x, u x) ≤ 1
  target : (𝔼 x, v x) ≤ 1
  stable : Preserves R (toll u v)
  cap₁ : ∀ Y, R Y → crowd u Y ≤ M
  cap₂ : ∀ Y, R Y → crowd v Y ≤ M

variable {R : Family N A → Prop} {M : ℝ} {u v : A → ℝ}

theorem rms_restrict (R : Family N A → Prop) (f : Family N A → ℝ) :
    rms (restrict R f) ≤ rms f := by
  apply sqrt_le_sqrt
  apply expect_le_expect
  intro Y _
  by_cases h : R Y
  · rw [restrict,flag_yes h,one_mul]
  rw [restrict,flag_no h,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

namespace Cut

variable (h : Cut R u v M)
include h

theorem reverse : Cut R v u M :=
  ⟨h.positive,h.finish,h.start,h.target,h.source,h.stable.exchange,h.cap₂,h.cap₁⟩

theorem control : Controlled (N:=N) (limited u v M) M := by
  simpa only [mul_one] using limited_control (N:=N) h.start h.finish h.positive h.source h.target

theorem limited_eq {Y : Family N A} (hy : R Y) (p : Move N A) :
    limited u v M Y p = toll u v Y p := by
  rw [limited,flag_yes (h.cap₂ _ hy),one_mul]
  by_cases hp : toll u v Y p = 0
  · rw [hp,zero_mul]
  rw [flag_yes (h.cap₁ _ ((h.stable Y p hp).mpr hy)),mul_one]

theorem norm (f : Family N A → ℝ) : rms (restrict R (shift u v f)) ≤ M * rms f := by
  have he : restrict R (shift u v f) = restrict R (run (limited u v M) f) := by
    funext Y
    by_cases hy : R Y
    · simp only [restrict,shift,run,h.limited_eq hy]
    simp only [restrict,flag_no hy,zero_mul]
  rw [he]
  exact (rms_restrict ..).trans (h.control.norm h.positive f)

theorem applies {f : Family N A → ℝ} (hf : Lives R f) : rms (shift u v f) ≤ M * rms f := by
  have he : Lives R (shift u v f) := hf.run h.stable
  exact he.same ▸ h.norm f

end Cut

end Turn

end CoulombBEC
