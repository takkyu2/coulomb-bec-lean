module

public import CoulombBEC.TransferRates

/-!
# Rejection of a route is detected on the actual reverse terminal distribution
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

namespace Transit

open Turn

variable {g : Gate} {K : ℝ} {n m : ℕ} [NeZero n] {Y : j.Point}
    {p q : Move b.N j.Vertex} {x : j.Tracks} (P Q : j.Transit g K n m)

variable [NeZero m]

def skip (E : ℝ) (Z : j.Point) :=
  j.transported E (fun y ↦ flag (P.lane.reject g j y)) Z

def raw (E : ℝ) (Y : j.Point) (p : Move b.N j.Vertex) :=
  P.fee Y p * j.flux E (change Y p) (fun x ↦ j.retained (x p.1))

def marked (E : ℝ) (Y : j.Point) (p : Move b.N j.Vertex) :=
  P.fee Y p * j.flux E (change Y p)
    (fun x ↦ flag (P.lane.accepts g j Y x) * j.retained (x p.1))

def accepted (E : ℝ) (Y : j.Point) := j.flux E Y (P.sample E Y)

variable (h : j.Usable E g K n)
include h

theorem accepted_term (Y : j.Point) (p : Move b.N j.Vertex) :
    j.flux E Y (P.term E Y p) = P.marked E Y p := by
  change j.flux E Y (fun x ↦ P.term E Y p x) = _
  by_cases hh : P.fee Y p ≠ 0
  · simp only [term,dite_eq_left hh,flux_scale]
    rw [(P.crossing hh).score_id h.exactGrid h.valid.1
      (by linarith only [h.side]) h.time h.scale.short h.scale.tube]
    rfl
  simp [term,marked,not_not.mp hh,flux]

theorem accepted_eq (Y : j.Point) :
    P.accepted E Y = 𝔼 p, P.marked E Y p := by
  rw [accepted,show P.sample E Y = (fun x ↦ 𝔼 p, P.term E Y p x) from rfl,flux_mean]
  exact expect_congr rfl fun p _ ↦ P.accepted_term h Y p

theorem accepted_nn (Y : j.Point) : 0 ≤ P.accepted E Y :=
  flux_nn h.valid h.time _ (fun x ↦ Finset.expect_nonneg fun p _ ↦ P.term_nn h.time E Y p x)

omit [NeZero m] in
theorem raw_lo (Y : j.Point) (p : Move b.N j.Vertex) :
    P.marked E Y p ≤ P.raw E Y p := by
  exact mul_le_mul_of_nonneg_left (flux_mono h.valid h.time
    (fun _ ↦ mul_le_of_le_one_left (flag_nn _) (flag_le _))) (P.fee_nn ..)

omit [NeZero m] in
theorem raw_hi (Y : j.Point) (p : Move b.N j.Vertex) :
    P.raw E Y p ≤ P.fee Y p * j.arrival E (change Y p) := by
  rw [arrival_eq_flux h.valid.1]
  exact mul_le_mul_of_nonneg_left (flux_mono h.valid h.time (fun _ ↦ flag_le _)) (P.fee_nn ..)

end Transit

end PathGrid

end CoulombBEC
