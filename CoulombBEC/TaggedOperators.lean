module

public import CoulombBEC.TransferOperator

/-!
# One and two distinct tagged moves with arbitrary functions on the arriving configurations
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

abbrev Tags (N : ℕ) (A : Type) := Family N A → Fin N → ℝ
abbrev Twins (N : ℕ) (A : Type) := Family N A → Fin N → Fin N → ℝ

def single (u v : A → ℝ) (G : Tags N A) (Y : Family N A) :=
  𝔼 p, toll u v Y p * G (change Y p) p.1

def double (u v : A → ℝ) (H : Twins N A) (Y : Family N A) :=
  𝔼 p, 𝔼 q, toll u v Y p * toll u v Y q *
    (flag (p.1 ≠ q.1) * H (change (change Y p) q) p.1 q.1)

def shift (u v : A → ℝ) (f : Family N A → ℝ) := run (toll u v) f

theorem shift_eq (u v : A → ℝ) (f : Family N A → ℝ) :
    shift u v f = single u v (fun Y _ ↦ f Y) := rfl

omit [Fintype A] in
theorem toll_chain {u v : A → ℝ} (h : ∀ x, u x * v x = 0)
    (Y : Family N A) (p q : Move N A) :
    toll u v Y p * toll u v (change Y p) q =
      toll u v Y p * toll u v Y q * flag (p.1 ≠ q.1) := by
  by_cases he : p.1 ≠ q.1
  · rw [flag_yes he,mul_one,toll,toll,fixed he.symm]
    rfl
  rw [flag_no he,mul_zero,toll,toll,← not_not.mp he,changed]
  rw [mul_assoc,← mul_assoc (u p.2),h,zero_mul,mul_zero]

theorem single_shift {u v : A → ℝ} (h : ∀ x, u x * v x = 0) (G : Tags N A) :
    shift u v (single u v G) = double u v (fun Y _ i ↦ G Y i) := by
  funext Y
  simp only [shift,single,run,double,mul_expect]
  refine expect_congr rfl fun p _ ↦ expect_congr rfl fun q _ ↦ ?_
  rw [← mul_assoc,toll_chain h,mul_assoc (_ * _) (flag _)]

theorem shift_shift {u v : A → ℝ} (h : ∀ x, u x * v x = 0) (f : Family N A → ℝ) :
    shift u v (shift u v f) = double u v (fun Y _ _ ↦ f Y) :=
  single_shift h (fun Y _ ↦ f Y)

end Turn

end CoulombBEC
