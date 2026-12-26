module

public import CoulombBEC.GroupAverages

/-!
# A single test evaluated at the union of two retained groups
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [DecidableEq I] {s t : Finset I} {f g q : (I → A) → ℝ}

theorem Uses.rest (h : Uses (s ∪ t) q) (y : I → A) :
    Uses t (fun z ↦ q (patch s z y)) := by
  intro z w he
  refine h _ _ fun i hi ↦ ?_
  by_cases ha : i ∈ s
  · rw [patch_in ha,patch_in ha]
  rw [patch_out ha,patch_out ha,he _ ((mem_union.mp hi).resolve_left ha)]

variable [Fintype I] [Fintype A]

def foldTest (s : Finset I) (g q : (I → A) → ℝ) (y : I → A) :=
  𝔼 z, q (patch s z y) * g z

theorem fold_uses (s : Finset I) (g q : (I → A) → ℝ) : Uses s (foldTest s g q) := by
  intro y w he
  exact expect_congr rfl fun z _ ↦ congrArg (· * g z) (uses_patch s z q y w he)

theorem fold_nn (hg : ∀ x, 0 ≤ g x) (hq : ∀ x, 0 ≤ q x) (s : Finset I) (y : I → A) :
    0 ≤ foldTest s g q y :=
  Finset.expect_nonneg fun z _ ↦ mul_nonneg (hq _) (hg z)

theorem fold_mean [Nonempty A] (hf : Uses s f) (hg : Uses t g) (hd : Disjoint s t)
    (q : (I → A) → ℝ) :
    (𝔼 y, foldTest s g q y * f y) = 𝔼 x, q x * (f x * g x) := by
  rw [avg_redraw s (fun x ↦ q x * (f x * g x))]
  simp only [foldTest,redraw,expect_mul]
  rw [Finset.expect_comm]
  refine expect_congr rfl fun z _ ↦ expect_congr rfl fun y _ ↦ ?_
  rw [hf.read,hg.keep hd.symm]
  ring

end CoulombBEC
