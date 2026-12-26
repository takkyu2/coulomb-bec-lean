module

public import CoulombBEC.TransferMask

/-!
# A two-edge probability weight and exact path reversal
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

abbrev Trail (N : ℕ) (A : Type) := Family N A → Move N A → Move N A → ℝ

def edge (u v : A → ℝ) (H : Kernel N A) :=
  𝔼 Y, 𝔼 p, toll u v Y p * H Y p

def trail (u v : A → ℝ) (H : Trail N A) :=
  𝔼 Y, 𝔼 p, toll u v Y p * (𝔼 q, toll u v (change Y p) q * H Y p q)

theorem edge_rev (u v : A → ℝ) (H : Kernel N A) :
    edge u v H = edge v u (fun Y p ↦ H (change Y p) (back Y p)) := by
  rw [edge,swap]
  simp only [toll_rev,edge]

theorem trail_rev (u v : A → ℝ) (H : Trail N A) :
    trail u v H = trail v u (fun Y q p ↦
      H (change (change Y q) p) (back (change Y q) p) (back Y q)) := by
  rw [trail,swap]
  simp only [swapped,toll_rev,mul_expect]
  conv_lhs =>
    arg 2
    ext Y
    rw [Finset.expect_comm]
  rw [swap,trail]
  simp only [toll_rev,mul_expect]
  exact expect_congr rfl fun Y _ ↦ expect_congr rfl fun p _ ↦
    expect_congr rfl fun q _ ↦ by ring

theorem trail_parallel {u v : A → ℝ} (h : ∀ x, u x*v x = 0) (H : Trail N A) :
    trail u v H =
      𝔼 Y, 𝔼 p, 𝔼 q, toll u v Y p * toll u v Y q * (flag (p.1 ≠ q.1) * H Y p q) := by
  simp only [trail,mul_expect]
  refine expect_congr rfl fun Y _ ↦ expect_congr rfl fun p _ ↦ expect_congr rfl fun q _ ↦ ?_
  rw [← mul_assoc,toll_chain h,mul_assoc (_ * _) (flag _)]

end Turn

end CoulombBEC
