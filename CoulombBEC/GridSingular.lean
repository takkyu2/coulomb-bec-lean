module

public import CoulombBEC.BridgeSingular
public import CoulombBEC.CoreSquare
public import CoulombBEC.ShortBudget

/-!
# Direct estimates against the moving Coulomb core in the iterated limit
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E U B : ℝ} {F : FieldFn b.N}

def PathGrid.pin (j : PathGrid b τ) (y : j.Vertex) := pinnedWeight (T:=j.n+1) b.side j.s y
def PathGrid.walk (j : PathGrid b τ) (y : j.Vertex) := walkHeat b.side j.s j.m (j.n+1) y
def PathGrid.rhoCore (j : PathGrid b τ) (x : j.Vertex) := cappedCore b.side j.cap (meshSite x)
def PathGrid.rhoGreen (j : PathGrid b τ) (x : j.Vertex) := cappedGreen b.side j.cap (meshSite x)
def PathGrid.tagPosition (j : PathGrid b τ) (x : j.Track) (i : Fin j.n) :=
  originTrack x i.castSucc.succ

def PathGrid.Fine (j : PathGrid b τ) (M : ℝ) : Prop :=
  Resolved b.side j.s j.m (j.n+1) ∧ exp M * sliceRoot j.s ≤ 1 ∧
    ∀ z : j.Vertex, SpatialBound b.side 2 (fun a ↦ j.rhoCore (a-z))

theorem slice_vanish (b : Box) (E : ℝ) (F : FieldFn b.N) (hτ : 0 < τ) :
    Tendsto (fun j ↦ sliceRoot j.s) (refinements b τ E F) (𝓝 0) := by
  have ht := (grid_clock b E F hτ).mono_right nhdsWithin_le_nhds
  simpa only [sliceRoot,sqrt_zero] using (ht.sqrt.sqrt)

theorem grid_fine (b : Box) (E : ℝ) (F : FieldFn b.N) (hl : 1 < b.side/2)
    (hτ : 0 < τ) (M : ℝ) :
    ∀ᶠ j in refinements b τ E F, j.Fine M := by
  have ht := (slice_vanish b E F hτ).const_mul (exp M)
  rw [mul_zero] at ht
  have hc : ∀ᶠ j in refinements b τ E F,
      ∀ z : j.Vertex, SpatialBound b.side 2 (fun a ↦ j.rhoCore (a-z)) := by
    apply in_refinements.mpr
    refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun D ↦ ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hr
    exact (cap_grid_square hl hr).mono fun m hm _ _ _ ↦ hm
  exact (resolve_grid b E F hτ).and ((ht.eventually_le_const zero_lt_one).and hc)

variable {j : PathGrid b τ} {M : ℝ} {y : j.Vertex}

theorem PathGrid.Fine.moving_core (h : j.Fine M) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hy : siteRadius b.side (meshSite y) ≤ B/128)
    {q : j.Track → ℝ} (hq : ∀ x, 0 ≤ q x) (hm : (𝔼 x, q x) = j.walk y)
    (hb : ∀ x, q x ≤ exp U * j.pin y x) (hv : U ≤ M) (z : Fin j.n → j.Vertex) :
    (𝔼 x, q x * ∑ i, j.s * j.rhoCore (j.tagPosition x i - z i)) ≤
      movingPrice B τ 2 U * j.walk y := by
  have hh (i : Fin j.n) (a : j.Vertex) : 0 ≤ j.rhoCore (a - z i) :=
    cappedCore_nn b.side_pos _ _
  exact h.1.moving_bound hl (j.step_pos hτ) (by push_cast; exact j.duration) hτ ht hy
    zero_lt_two hh (fun i ↦ h.2.2 (z i)) hq hm hb
      ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr hv) (sqrt_nonneg _)).trans h.2.1)

end CoulombBEC
