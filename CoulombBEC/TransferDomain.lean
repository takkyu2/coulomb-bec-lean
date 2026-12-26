module

public import CoulombBEC.TaggedOperators

/-!
# Restricting all moves to the same invariant population sector
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

def restrict (S : Family N A → Prop) (f : Family N A → ℝ) (Y : Family N A) := flag (S Y)*f Y

def Lives (S : Family N A → Prop) (f : Family N A → ℝ) := ∀ Y, ¬S Y → f Y = 0

def Preserves (S : Family N A → Prop) (T : Kernel N A) :=
  ∀ (Y : Family N A) (p : Move N A), T Y p ≠ 0 → (S (change Y p) ↔ S Y)

variable {R : Family N A → Prop} {T : Kernel N A} {f y : Family N A → ℝ} {u v : A → ℝ}

theorem restricted (R : Family N A → Prop) (f : Family N A → ℝ) :
    Lives R (restrict R f) := fun Y h ↦ by rw [restrict,flag_no h,zero_mul]

theorem Lives.same (h : Lives R f) : restrict R f = f := by
  funext Y
  by_cases he : R Y
  · rw [restrict,flag_yes he,one_mul]
  rw [restrict,h Y he,mul_zero]

theorem Lives.add (h : Lives R f) (hy : Lives R y) : Lives R (f+y) :=
  fun Y he ↦ by simp only [Pi.add_apply,h Y he,hy Y he,add_zero]

theorem Lives.sub (h : Lives R f) (hy : Lives R y) : Lives R (f-y) :=
  fun Y he ↦ by simp only [Pi.sub_apply,h Y he,hy Y he,sub_zero]

theorem Preserves.reverse (h : Preserves R T) : Preserves R (flip T) := by
  intro Y p he
  have ht := h (change Y p) (back Y p) he
  rw [swapped] at ht
  exact ht.symm

theorem Preserves.exchange (h : Preserves R (toll u v)) : Preserves R (toll v u) := by
  rw [← reverse_all]
  exact h.reverse

variable [Fintype A]

theorem Preserves.trim (h : Preserves R T) (f : Family N A → ℝ) :
    restrict R (run T f) = run T (restrict R f) := by
  funext Y
  rw [restrict,run,run,mul_expect]
  apply expect_congr rfl
  intro p _
  by_cases hp : T Y p = 0
  · rw [hp,zero_mul,mul_zero,zero_mul]
  rw [restrict,h Y p hp,mul_left_comm]

theorem Lives.run (hf : Lives R f) (h : Preserves R T) : Lives R (Turn.run T f) := by
  have he := h.trim f
  rw [hf.same] at he
  rw [← he]
  exact restricted _ _

end Turn

end CoulombBEC
