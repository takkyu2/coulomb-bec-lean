module

public import CoulombBEC.ScalarTransfer

/-!
# Exact integration by parts for the same-face motion
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u : A → ℝ} {R : Family N A → Prop} {M : ℝ} {f : Family N A → ℝ}

def drop (f : Family N A → ℝ) (Y : Family N A) (p : Move N A) := f Y - f (change Y p)

def dissipate (u : A → ℝ) (f : Family N A → ℝ) (Y : Family N A) :=
  𝔼 p, toll u u Y p * drop f Y p

theorem dissipation (hu : (𝔼 x, u x) = 1) (f : Family N A → ℝ) (Y : Family N A) :
    dissipate u f Y = crowd u Y * f Y - shift u u f Y := by
  simp only [dissipate,drop,mul_sub,expect_sub_distrib,← expect_mul]
  change total (toll u u) Y * _ - _ = _
  rw [total_toll,hu,mul_one]
  rfl

theorem form_drop (u : A → ℝ) (f g : Family N A → ℝ) :
    bracket g (dissipate u f) = edge u u (fun Y p ↦ g Y * drop f Y p) := by
  simp only [bracket,dissipate,edge,mul_expect]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by ring

theorem drop_twice (u : A → ℝ) (f g : Family N A → ℝ) :
    2*bracket g (dissipate u f) = edge u u (fun Y p ↦ drop g Y p * drop f Y p) := by
  rw [form_drop,two_mul]
  conv_lhs =>
    rhs
    rw [edge_rev]
  simp only [edge,drop,swapped,← expect_add_distrib]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by ring

theorem payoff (g : Family N A → ℝ) (d : Family N A → ℝ) :
    square d ≤ square (d-g) + 2*bracket g d := by
  rw [square_diff,bracket_swap]
  linarith only [square_nn g]

end Turn

end CoulombBEC
