module

public import CoulombBEC.TransverseResidual

/-!
# The wave arriving at the final slice and its closed marginal
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

def arrival (j : PathGrid b τ) (E : ℝ) :=
  landing (gridFree b.side j.s j.m) (gridWeight b E j.s j.cap j.m) j.u j.n

theorem test_arrival (j : PathGrid b τ) (E : ℝ) (H : j.Point → ℝ) :
    (𝔼 y, j.atEnd E y * H y) = 𝔼 y, j.arrival E y * j.u y * H y := by
  have hh := j.split_avg E (fun p ↦ H (j.finish p))
  simp only [finish,bringHome,Fin.snoc_last,← expect_mul] at hh
  exact hh.symm.trans (bridge_final ..)

theorem marginal_eq (j : PathGrid b τ) (E : ℝ) (z : j.Point) :
    j.atEnd E z = j.arrival E z * j.u z := by
  classical
  have hh := j.test_arrival E (fun y ↦ if y = z then 1 else 0)
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,div_left_inj₀ (by simp)] at hh
  simpa only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using hh

theorem arrival_positive (hv : j.Valid E) (hτ : 0 < τ) (z : j.Point) : 0 < j.arrival E z :=
  pos_of_mul_pos_left ((j.marginal_eq E z) ▸ hv.end_pos hτ z) (hv.1.pos z).le

theorem arrival_bound (hj : j.Ready E) (hτ : 0 < τ) (ht : τ ≤ 1) :
    rms (j.arrival E - j.u) ≤ 10*j.err :=
  GroundMesh.landing_bound hj.1 (j.step_pos hτ).le hj.2.1.le ((j.inner_duration hτ).trans ht)

theorem arrival_l2 (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ E F, rms (j.arrival E) ≤ 2 := by
  filter_upwards [grid_ready b τ E F,(grid_error b τ E F).eventually_le_const
    (show (0:ℝ) < 1/10 by norm_num)] with j hj he
  apply (rms_add_bound _ j.u).trans
  rw [hj.1.1.2.1]
  linarith only [arrival_bound hj.1 hτ ht,show j.err ≤ 1/10 from he]

end PathGrid

end CoulombBEC
