module

public import CoulombBEC.GridDistance
public import CoulombBEC.ReturningWave
public import CoulombBEC.MatrixDefect

/-!
# Strong sampled endpoint convergence and the displacement estimate
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

open PathGrid

variable {τ E : ℝ}

theorem landing_limit (hF : MemLp F 2 volume) (hτ : 0 < τ) (ht : τ ≤ 1) :
    Tendsto (fun j : PathGrid b τ ↦ waveSize (meshLift (j.arrival E) - F))
      (refinements b τ E F) (𝓝 0) := by
  have he := (grid_error b τ E F).const_mul 11
  rw [mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ ↦ waveSize_nn _)
  filter_upwards [grid_ready b τ E F] with j hj
  have hs := waveSize_triangle (meshLift_lp (j.arrival E)) (meshLift_lp j.u) hF
  rw [← meshLift_sub,meshLift_size] at hs
  linarith only [hs,arrival_bound hj.1 hτ ht,hj.2]

theorem landing_distance (hF : MemLp F 2 volume) (hτ : 0 < τ) (ht : τ ≤ 1)
    (C : ℝ) :
    ∀ᶠ j in refinements b τ E F, ∀ r : j.Vertex,
      len b (step b F (meshSite r)) ≤ C →
      Turn.distance (j.arrival E) r ≤ (C+1)^2 / b.density := by
  have he := ((landing_limit (E:=E) hF hτ ht).const_mul (√b.density)).const_mul 2
  simp only [mul_zero] at he
  filter_upwards [he.eventually_le_const zero_lt_one] with j hj r hr
  rw [distance_lift]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (len_nn ..)
    ((len_step_near hF (meshLift_lp (j.arrival E)) (meshSite r)).trans (add_le_add hr hj)) 2)
    b.density_pos.le

end Walk

end CoulombBEC
