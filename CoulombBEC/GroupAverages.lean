module

public import CoulombBEC.PinnedCoordinates

/-!
# Coordinate restrictions of tests and block independence
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [DecidableEq I] {s t : Finset I} {f g : (I → A) → ℝ}

theorem Uses.both (hf : Uses s f) (hg : Uses s g) :
    Uses s (fun z ↦ f z * g z) := by
  simpa only [union_idempotent] using hf.merge hg

theorem uses_patch (s : Finset I) (x : I → A) (f : (I → A) → ℝ) :
    Uses s (fun y ↦ f (patch s x y)) := by
  intro y z hy
  exact congrArg f (funext fun i ↦ by
    by_cases hi : i ∈ s
    · rw [patch_in hi,patch_in hi,hy i hi]
    rw [patch_out hi,patch_out hi])

theorem Uses.patch_val (hf : Uses s f) (hs : s ⊆ t) (x y : I → A) :
    f (patch t x y) = f y := (hf.mono hs).read x y

variable [Fintype I]

theorem Uses.skip (hf : Uses tᶜ f) (s : Finset I) (x y : I → A) :
    f (patch (s ∪ t) x y) = f (patch s x y) := by
  refine hf _ _ fun i hi ↦ ?_
  simp [patch,mem_compl.mp hi]

variable [Fintype A]

theorem Uses.redraw (hf : Uses s f) (hs : s ⊆ t) (x : I → A) :
    CoulombBEC.redraw t f x = 𝔼 y, f y := by
  simp only [CoulombBEC.redraw,hf.patch_val hs]

theorem redraw_union_prod [Nonempty A] (hd : Disjoint s t) (hf : Uses tᶜ f) (hg : Uses t g) (x : I → A) :
    redraw (s ∪ t) (fun y ↦ f y * g y) x = redraw s f x * (𝔼 y, g y) := by
  simp only [redraw,hf.skip,hg.patch_val (show t ⊆ s ∪ t from subset_union_right)]
  exact (uses_patch s x f).independent hg hd

theorem redraw_scale (s : Finset I) (c : ℝ) (f : (I → A) → ℝ) (x : I → A) :
    redraw s (fun y ↦ c*f y) x = c * redraw s f x := by
  simp only [redraw,← mul_expect]

theorem redraw_le (s : Finset I) (x : I → A) (h : ∀ y, f y ≤ g y) :
    redraw s f x ≤ redraw s g x := expect_le_expect fun _ _ ↦ h _

theorem uses_redraw (s : Finset I) (f : (I → A) → ℝ) :
    Uses sᶜ (redraw s f) := by
  intro x y he
  refine expect_congr rfl fun z _ ↦ congrArg f (funext fun i ↦ ?_)
  by_cases hi : i ∈ s
  · rw [patch_in hi,patch_in hi]
  rw [patch_out hi,patch_out hi,he i (mem_compl.mpr hi)]

end CoulombBEC
