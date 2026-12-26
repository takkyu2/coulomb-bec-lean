module

public import CoulombBEC.TransferSlot

/-!
# Exchange of insertion labels in the symmetric sector
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

theorem Bosonic.two {f : Family N A → ℝ} (hf : Bosonic f) (Y : Family N A)
    {i j : Fin N} (h : i ≠ j) (x y : A) :
    f (change (change Y (i,x)) (j,y)) = f (change (change Y (i,y)) (j,x)) := by
  rw [← hf (Equiv.swap i j) (change (change Y (i,x)) (j,y))]
  congr 1
  funext l
  by_cases hl : l = i
  · subst l
    simp [change,h]
  by_cases hl' : l = j
  · subst l
    simp [change,h]
  simp [change,Equiv.swap_apply_of_ne_of_ne hl hl',hl,hl']

variable [Fintype A]

theorem Bosonic.exchange {f : Family N A → ℝ} (hf : Bosonic f) (u v : A → ℝ)
    (Y : Family N A) {i j : Fin N} (h : i ≠ j) :
    action u v i (action v u j f) Y = action v v i (action u u j f) Y := by
  simp only [action,slot,mul_expect]
  rw [Finset.expect_comm]
  refine expect_congr rfl fun y _ ↦ expect_congr rfl fun x _ ↦ ?_
  rw [hf.two Y h x y]
  simp only [change,Function.update_of_ne h.symm]
  ring

theorem self_action (u v : A → ℝ) (f : Family N A → ℝ) (Y : Family N A) (i : Fin N) :
    action u v i (action v u i f) Y = square u * action v v i f Y := by
  rw [action,slot,square_eq,expect_mul,mul_expect]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [action,slot_flat,action]
  simp only [change,Function.update_self]
  ring

theorem separate_action {u v : A → ℝ} (h : ∀ x, u x * v x = 0)
    (f : Family N A → ℝ) (Y : Family N A) (i : Fin N) :
    action v v i (action u u i f) Y = 0 := by
  rw [action,slot]
  suffices (𝔼 x, v x * action u u i f (change Y (i,x))) = 0 by rw [this,mul_zero]
  rw [expect_eq_sum_div_card,sum_eq_zero,zero_div]
  intro x _
  rw [action,← mul_assoc]
  simp only [change,Function.update_self,mul_comm (v x),h,zero_mul]

end Turn

end CoulombBEC
