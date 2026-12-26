module

public import CoulombBEC.PhysicalPanel

/-!
# Volume-free and large-density conditions for the panel estimate
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

open Sway

variable {k n m : ℕ} [NeZero n] {g : Gate} {R K : ℝ} {a : Sway.Square k → Cell n}

variable {τ E δ : ℝ} {j : PathGrid b τ}

open Turn

variable {η α : ℝ}

def loss := 8*recoverCost threshold + 2

theorem loss_pos : 0 < loss := by
  have := recoverCost_pos threshold_pos.le
  unfold loss
  positivity

def passage (g : Gate) (τ : ℝ) (k : ℕ) :=
  4*(PathGrid.Transit.cost g (ceiling g) τ * Frame.damped k)

def spoil (g : Gate) (k : ℕ) (d : ℝ) :=
  16*(area k * threshold)^2 * PathGrid.refuse g d * d

structure Tuned (g : Gate) (τ δ η : ℝ) (k : ℕ) : Prop where
  pos : 0 < η
  time : 0 < τ
  short : τ ≤ g.horizon
  tube : τ ≤ tubeTime
  margin : g.a ≤ g.count/4
  breadth : 50 ≤ g.L
  budget : ∃ α : ℝ, 0 < α ∧ payment threshold α η (PathGrid.fee threshold * τ) Walk.localBill
  narrow : Narrow k δ η
  lanes : passage g τ k ≤ η/2

structure Sufficient (b : Box) (g : Gate) (τ η : ℝ) (n k : ℕ) [NeZero n] : Prop where
  calibrated : g.Calibrated b τ n
  outlay : 16*g.growth τ / Sway.charge ≤ b.density
  reject : spoil g k b.density ≤ η/2

theorem scale_payment (b : Box)
    (h : payment threshold α η (PathGrid.fee threshold * τ) Walk.localBill) :
    payment threshold α (η/b.density) (PathGrid.fee threshold * τ/b.density)
      (Walk.localBill/b.density) := by
  unfold payment
  simp only [← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right h.1 b.density_pos.le,
    div_le_div_of_nonneg_right h.2.1 b.density_pos.le,
    div_le_div_of_nonneg_right h.2.2.1 b.density_pos.le,
    div_le_div_of_nonneg_right h.2.2.2.1 b.density_pos.le,h.2.2.2.2⟩

theorem lane_budget (h : Tuned g τ δ η k) (hs : Sufficient b g τ η n k) :
    4*(PathGrid.Transit.cost g (ceiling g) τ / b.density * Frame.damped k +
      4*(area k * threshold)^2*PathGrid.refuse g b.density) ≤ η/b.density := by
  rw [le_div_iff₀ b.density_pos]
  have he := add_le_add h.lanes hs.reject
  unfold passage spoil at he
  rw [add_halves] at he
  refine le_trans (le_of_eq ?_) he
  have := b.density_pos
  field_simp
  ring

end Fluct

end CoulombBEC
