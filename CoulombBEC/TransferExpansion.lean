module

public import CoulombBEC.SecondTransfer

/-!
# Expansion of tagged insertions at a common baseline
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

def mark (f : Family N A → ℝ) (c : Tags N A) : Tags N A := fun Y i ↦ f Y * c Y i
def marks (f : Family N A → ℝ) (c : Twins N A) : Twins N A := fun Y i k ↦ f Y * c Y i k

theorem double_comm (u v : A → ℝ) (c : Twins N A) :
    double u v c = double u v (fun Y i k ↦ c Y k i) := by
  funext Y
  rw [double,Finset.expect_comm,double]
  refine expect_congr rfl fun p _ ↦ expect_congr rfl fun q _ ↦ ?_
  by_cases h : p.1 = q.1
  · simp [h,flag]
  rw [commute (p:=q) (q:=p) (Ne.symm h),mul_comm (toll u v Y q),
    flag_yes (Ne.symm h),flag_yes h]

theorem single_expand {u v : A → ℝ} (c : Tags N A) (p : ℝ) (f : Family N A → ℝ) :
    single u v (mark f (fun Y i ↦ p + c Y i)) =
      p • shift u v f + single u v (mark f c) := by
  funext Y
  simp only [shift_eq,single,mark,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_expect,
    ← expect_add_distrib]
  exact expect_congr rfl fun _ _ ↦ by ring

theorem double_expand {u v : A → ℝ} (h : ∀ x, u x * v x = 0)
    (c : Tags N A) (d : Twins N A) (p : ℝ) (f : Family N A → ℝ) :
    double u v (marks f (fun Y i k ↦ p^2 + p*c Y k + p*c Y i + d Y i k)) =
      p^2 • shift u v (shift u v f) +
        (2*p) • shift u v (single u v (mark f c)) + double u v (marks f d) := by
  have he : (2*p) • shift u v (single u v (mark f c)) =
      p • double u v (fun Y _ i ↦ mark f c Y i) +
      p • double u v (fun Y i _ ↦ mark f c Y i) := by
    rw [single_shift h,double_comm u v (fun Y i _ ↦ mark f c Y i),← add_smul,two_mul]
  rw [he,shift_shift h]
  funext Y
  simp only [double,mark,marks,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_expect,
    ← expect_add_distrib]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by ring

end Turn

end CoulombBEC
