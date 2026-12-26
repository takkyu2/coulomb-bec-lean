module

public import CoulombBEC.RouteSeats

/-!
# Open-path transfer of a designated particle to a prescribed destination, before the second moment
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {n m : ℕ} [NeZero n] [NeZero m] {b : Box} {τ e M : ℝ} {j : PathGrid b τ}
    {g : Gate} {Y : j.Point}

theorem dispatch_nn {v D : ℝ} {R : Seats (Fin b.N) m} {W : j.Tracks → ℝ}
    (hτ : 0 < τ) (hw : j.ChoiceWeight v R W) (e : ℝ)
    (Y : j.Point) (a : j.Vertex) (hD : 1 ≤ D) (x : j.Tracks) :
    0 ≤ j.dispatch e Y R a hD W x := sum_nonneg fun _ _ ↦
  pulse_nn hτ hD (payment_nn R hw.nn) ..

namespace Crossing

variable (C : j.Crossing g Y n m)

def output (e : ℝ) (d : Detour n m) :=
  j.dispatch e Y (C.seats d) C.dest g.tube_large (C.lane.gain g j Y d)

def score (e : ℝ) (x : j.Tracks) := ∑ d, C.output e d x

def result := Function.update Y C.tag C.dest

theorem score_nn (hτ : 0 < τ) (e : ℝ) (x : j.Tracks) :
    0 ≤ C.score e x := sum_nonneg fun d _ ↦ dispatch_nn hτ (C.weight d) ..

theorem output_id (hj : j.Fine M) (hu : GridEndpoint j.u) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hs : τ ≤ tubeTime) (e : ℝ) (d : Detour n m) :
    j.flux e Y (C.output e d) = j.flux e C.result
      (fun x ↦ C.lane.gain g j Y d x * j.retained (x C.tag)) := by
  refine hj.dispatch_id hu hl hτ ht hs g.tube_large (C.adj d) e ?_
  intro x hx i
  exact pos_of_mul_pos_right (zero_lt_one.trans_le ((C.weight d).funded x hx i)) (g.inverse_pos b).le

theorem score_id (hj : j.Fine M) (hu : GridEndpoint j.u) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hs : τ ≤ tubeTime) (e : ℝ) :
    j.flux e Y (C.score e) = j.flux e C.result
      (fun x ↦ flag (C.lane.accepts g j Y x) * j.retained (x C.tag)) := by
  unfold score
  rw [flux_sum]
  simp_rw [C.output_id hj hu hl hτ ht hs e]
  rw [← flux_sum]
  apply congrArg (j.flux e _)
  funext x
  rw [← sum_mul,C.lane.gain_total]

omit [NeZero m] in
theorem accepted (hg : g.Scale b) (hn : 8 ≤ n) (x : j.Tracks)
    (hx : ¬C.lane.reject g j (bringHome C.result x)) : C.lane.accepts g j Y x := by
  refine C.lane.accepted_of_not_rejected hg hn (I:={C.tag}) ?_ (by simp) hx
  intro i hi
  exact Function.update_of_ne (show i ≠ C.tag from fun he ↦ hi (mem_singleton.mpr he)) _ _

end Crossing
end PathGrid

namespace PathGrid.Crossing

variable {n m : ℕ} [NeZero n] [NeZero m] {b : Box} {τ : ℝ} {j : PathGrid b τ}
    {g : Gate} {Y : j.Point} {C : j.Crossing g Y n m} {d : Detour n m}

theorem output_zero (h : ¬∃ y, C.lane.chosen g j Y d y) (e : ℝ) (x : j.Tracks) :
    C.output e d x = 0 := by
  have hz : ∀ y, C.lane.gain g j Y d y = 0 := fun y ↦ flag_no fun hy ↦ h ⟨y,hy⟩
  simp [output,dispatch,pulse,pivot,PathGrid.score,insertLaw,payment,redraw,hz]

end PathGrid.Crossing

end CoulombBEC
