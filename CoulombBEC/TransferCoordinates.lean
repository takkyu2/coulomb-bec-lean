module

public import CoulombBEC.MeanSquares

/-!
# One-coordinate moves and their exact reversal
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

abbrev Family (N : ℕ) (A : Type) := Fin N → A
abbrev Move (N : ℕ) (A : Type) := Fin N × A
abbrev Kernel (N : ℕ) (A : Type) := Family N A → Move N A → ℝ

def change (Y : Family N A) (p : Move N A) : Family N A := Function.update Y p.1 p.2
def back (Y : Family N A) (p : Move N A) : Move N A := (p.1,Y p.1)

variable {Y : Family N A} {p q : Move N A}

@[simp] theorem changed (Y : Family N A) (p : Move N A) : change Y p p.1 = p.2 :=
  Function.update_self ..

theorem fixed {i : Fin N} (hi : i ≠ p.1) : change Y p i = Y i :=
  Function.update_of_ne hi _ _

@[simp] theorem swapped (Y : Family N A) (p : Move N A) :
    change (change Y p) (back Y p) = Y := by simp [change,back]

@[simp] theorem returned (Y : Family N A) (p : Move N A) :
    back (change Y p) (back Y p) = p := by simp [back]

theorem commute (h : p.1 ≠ q.1) :
    change (change Y p) q = change (change Y q) p := by
  funext a
  by_cases ha : a = p.1
  · subst a
    rw [fixed h,changed,changed]
  by_cases hb : a = q.1
  · subst a
    rw [changed,fixed h.symm,changed]
  rw [fixed hb,fixed ha,fixed ha,fixed hb]

def toll (u v : A → ℝ) (Y : Family N A) (p : Move N A) := v (Y p.1) * u p.2

theorem toll_rev (u v : A → ℝ) (Y : Family N A) (p : Move N A) :
    toll u v (change Y p) (back Y p) = toll v u Y p := by simp [toll,back,mul_comm]

variable [Fintype A]

theorem swap (H : Kernel N A) :
    (𝔼 Y, 𝔼 p, H Y p) = 𝔼 Y, 𝔼 p, H (change Y p) (back Y p) := by
  simp_rw [avg_pair]
  rw [Finset.expect_comm,Finset.expect_comm (f:=fun Y i ↦
    𝔼 a, H (change Y (i,a)) (back Y (i,a)))]
  exact expect_congr rfl fun i _ ↦ avg_swap i (fun Y a ↦ H Y (i,a))

end Turn

end CoulombBEC
