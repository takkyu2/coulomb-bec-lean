module

public import CoulombBEC.TrailDifference

/-!
# Jump energy as the slot gap and two intra-face variances
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v : A → ℝ}

def localVar (u : A → ℝ) (f : Family N A → ℝ) :=
  (𝔼 Y, crowd u Y * (f Y)^2) - bracket f (shift u u f)

theorem edge_mass (u : A → ℝ) (hv : (𝔼 x,v x) = 1) (f : Family N A → ℝ) :
    edge v u (fun Y _ ↦ f Y ^ 2) = 𝔼 Y, crowd u Y * f Y ^ 2 := by
  refine expect_congr rfl fun Y _ ↦ ?_
  rw [← expect_mul]
  change total (toll v u) Y * _ = _
  rw [total_toll,hv,mul_one]

theorem edge_pair (u v : A → ℝ) (f : Family N A → ℝ) :
    edge u v (fun Y p ↦ f Y * f (change Y p)) = bracket f (shift u v f) := by
  simp only [edge,bracket,shift,run,mul_expect]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by ring

theorem jump_id [Nonempty A] (hu : (𝔼 x,u x) = 1) (hv : (𝔼 x,v x) = 1)
    (f : Family N A → ℝ) :
    jump u v f = gap u v f + localVar u f + localVar v f := by
  rw [gap_id,localVar,localVar,← edge_mass u hv,← edge_mass v hu,← edge_pair u v,
    edge_rev v u]
  have he : jump u v f = edge u v (fun Y p ↦ f (change Y p) ^ 2) -
      2 * edge u v (fun Y p ↦ f Y * f (change Y p)) +
      edge u v (fun Y _ ↦ f Y ^ 2) := by
    simp only [jump,edge,mul_expect,← expect_sub_distrib,← expect_add_distrib]
    exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by ring
  rw [he]
  ring

theorem Cut.jump_le {R : Family N A → Prop} {M : ℝ} (h : Cut R u v M) (f : Family N A → ℝ) :
    jump u v (restrict R f) ≤ jump u v f := by
  refine expect_le_expect fun Y _ ↦ expect_le_expect fun p _ ↦ ?_
  by_cases ht : toll u v Y p = 0
  · simp only [ht,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ (toll_nn h.start h.finish Y p)
  simp only [restrict,propext (h.stable Y p ht)]
  by_cases hr : R Y
  · simp [flag_yes hr]
  simp [flag_no hr,sq_nonneg]

end Turn

end CoulombBEC
