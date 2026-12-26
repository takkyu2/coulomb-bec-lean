module

public import CoulombBEC.FixedPayment

/-!
# A single deterministic factor controls the size of a record and its possible contact set
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Gate

def recordScale (g : Gate) := 5*(1+g.fringe)^2

theorem fringe_ge (g : Gate) : 1 ≤ (1+g.fringe)^2 :=
  one_le_pow₀ (le_add_of_nonneg_right g.fringe_pos.le)

theorem recordScale_ge (g : Gate) : 5 ≤ g.recordScale := by
  unfold recordScale
  linarith only [g.fringe_ge]

def inverseRate (g : Gate) := (g.count/2)⁻¹

theorem inverseRate_pos (g : Gate) : 0 < g.inverseRate := inv_pos.mpr (half_pos g.count_pos)

theorem inverse_eq (g : Gate) (b : Box) : g.inverse b = g.inverseRate / b.density := by
  simp only [inverse,minimum,mul_inv,inverseRate,div_eq_mul_inv]

def costRate (g : Gate) := 10*PathGrid.Pairing.relayConstant g.tube g.tube + 4*g.inverseRate

theorem costRate_pos (g : Gate) : 0 < g.costRate := by
  have := PathGrid.Pairing.relayConstant_pos g.tube_large g.tube_large
  have := g.inverseRate_pos
  unfold costRate
  positivity

end Gate

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

open Roof

def scale (U : Finset (Node n)) := g.recordScale * (C.reference + Roof.weight U)

theorem scale_nn (U : Finset (Node n)) : 0 ≤ C.scale U := by
  have := g.recordScale_ge
  have := C.reference_pos
  unfold scale
  positivity

theorem weight_le (U : Finset (Node n)) : 5*(Roof.weight U:ℝ) ≤ C.scale U := by
  have hn := g.recordScale_ge
  unfold scale
  linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) (Roof.weight U)),
    mul_pos (show 0 < g.recordScale by linarith) C.reference_pos]

theorem zone_le (hu : ∀ x ∈ U, 0 < x.2) : ((C.zone U).card:ℝ) ≤ C.scale U := by
  refine (C.zone_size hu).trans ?_
  rw [scale,Gate.recordScale]
  linarith only [mul_le_mul_of_nonneg_right g.fringe_ge C.reference_pos.le,C.reference_pos,
    mul_le_mul_of_nonneg_right g.fringe_ge (Nat.cast_nonneg (α:=ℝ) (Roof.weight U))]

variable {C}

theorem Recorded.scaled (h : C.Recorded p U) (hr : C.Below r p)
    (hu : ∀ x ∈ U, 0 < x.2) :
    (1+g.fringe)^2 * C.cost r ≤ C.scale U := by
  rw [scale,Gate.recordScale,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.cost hr hu,C.reference_pos]) (sq_nonneg _)

theorem Recorded.price (h : C.Recorded p U) (hr : C.Below r p)
    (hu : ∀ x ∈ U, 0 < x.2) : C.cost r ≤ C.scale U :=
  (le_mul_of_one_le_left (C.cost_pos _).le g.fringe_ge).trans (h.scaled hr hu)

theorem Recorded.band_size (h : C.Recorded p U) (hr : C.Below r p)
    (hu : ∀ x ∈ U, 0 < x.2) : ((C.band r).card:ℝ) ≤ C.scale U :=
  (Nat.cast_le.mpr (card_le_card (h.band hr))).trans (C.zone_le hu)

end Corridor

end CoulombBEC
