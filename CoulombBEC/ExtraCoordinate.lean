module

public import CoulombBEC.TransferMass

/-!
# Cancellation of the uniform label probability against the exceptional partner sum
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

theorem move_label (i : Fin N) (F : Move N A → ℝ) :
    (𝔼 q : Move N A, flag (i = q.1) * ∑ a, F (a,q.2)) = 𝔼 q, F q := by
  rw [avg_pair,avg_pair,Finset.expect_comm,Finset.expect_comm (f:=fun j x ↦ F (j,x))]
  apply expect_congr rfl
  intro x _
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
  congr 1
  rw [sum_eq_single i]
  · rw [flag_yes (show i = i from rfl),one_mul]
  · intro y _ hy
    rw [flag_no hy.symm,zero_mul]
  simp

theorem run_twice (K T : Kernel N A) (f : Family N A → ℝ) (Y : Family N A) :
    (𝔼 p, 𝔼 q, K Y p * T (change Y p) q * f (change (change Y p) q)) =
      run K (run T f) Y := by
  simp only [run,mul_assoc,mul_expect]

end Turn

end CoulombBEC
