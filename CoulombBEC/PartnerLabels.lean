module

public import CoulombBEC.DualExpense

/-!
# The exceptional partner is always in the same last bin, regardless of the detour
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

variable {r : (C.seats d).Pick} {s : (D.seats f).Pick}
  (h : (C.seats d).Ranked r l) (k : (D.seats f).Ranked s l)

def partners :=
  if C.tag = D.tag then j.binAt Y g.radius (meshSite (C.lane.lifted m 0))
  else {D.tag}

theorem last_pool :
    (C.seats d).pool (Seats.finalSlot m) =
      j.binAt Y g.radius (meshSite (C.lane.lifted m 0)) := by
  have he : d.inner C.lane (Seats.finalSlot m) = C.lane.lifted m 0 := by
    have hm := NeZero.pos m
    rw [Detour.inner,Seats.finalSlot,Detour.cell]
    dsimp only
    rw [show m-1+1 = m by omega]
    congr 1
    rw [Detour.rise,ite_eq_left (by omega),d.last]
  change j.binAt Y g.radius (meshSite (d.inner C.lane _)) = _
  rw [he]

theorem partner (r : (C.seats d).Pick) (s : (D.seats f).Pick) :
    ((C.seats d).relay r).other ((D.seats f).relay s) ∈ C.partners D := by
  rw [Relay.other,partners,← C.last_pool d]
  change (if C.tag = D.tag then _ else D.tag) ∈ _
  split
  · rw [Seats.last_take]
    exact (C.seats d).belongs r _
  exact mem_singleton_self _

def Possible (u : j.Tracks) :=
  ∃ (r : (C.seats d).Pick) (s : (D.seats f).Pick) (l : Fin b.N → ℕ)
    (h : (C.seats d).Ranked r l) (k : (D.seats f).Ranked s l) (y z : j.Tracks),
    (C.duo D d f h k).Spliced (C.closeSet D d f h k) y z u ∧
      C.lane.chosen g j Y d y ∧ D.lane.chosen g j Y f z

def multiplier (a : Fin b.N) (H : Finset (Fin m)) (u : j.Tracks) :=
  flag (C.Possible D d f u) * exp (C.fee D d f (C.reconstructed D a u) H)

theorem multiplier_nn (a : Fin b.N) (H : Finset (Fin m)) (u : j.Tracks) :
    0 ≤ C.multiplier D d f a H u := mul_nonneg (flag_nn _) (exp_pos _).le

end PathGrid.Crossing

end CoulombBEC
