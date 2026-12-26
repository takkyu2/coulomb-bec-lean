module

public import CoulombBEC.DetourSteps

/-!
# Concrete disjoint pools cut from the common terminal configuration
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] {g : Gate} {Y : j.Point}

structure Crossing (j : PathGrid b τ) (g : Gate) (Y : j.Point) (n m : ℕ) [NeZero n] where
  grid : g.Grid b n
  lane : Lane n m
  tag : Fin b.N
  dest : j.Vertex
  start : siteRadius b.side (meshSite dest - meshSite lane.entry) ≤ g.radius
  finish : tag ∈ j.binAt Y g.radius (meshSite lane.exitCell)

namespace Crossing

variable {x : j.Tracks}

variable (C D : j.Crossing g Y n m) (d f : Detour n m)

def pool (i : Fin m) := j.binAt Y g.radius (meshSite (d.inner C.lane i))

theorem not_in_pool (i : Fin m) : C.tag ∉ D.pool f i :=
  fun hi ↦ f.inner_exit_ne D.lane C.lane i (C.grid.same hi C.finish)

theorem same_layer {a : Fin b.N} {i k : Fin m} (hi : a ∈ C.pool d i) (hk : a ∈ D.pool f k) :
    i = k := Detour.inner_eq (C.grid.same hi hk)

def seats : Seats (Fin b.N) m where
  tag := C.tag
  pool := C.pool d
  exclude := C.not_in_pool C d
  distinct _ _ _ := C.same_layer C d d

theorem aligned : (C.seats d).Aligned (D.seats f) :=
  ⟨C.not_in_pool D f,D.not_in_pool C d,fun _ _ _ ↦ C.same_layer D d f⟩

theorem stock (hg : C.lane.chosen g j Y d x) (i : Fin m) :
    g.OpenCell j Y (meshSite (d.inner C.lane i)) x := hg.interior i

theorem ticket (hg : C.lane.chosen g j Y d x) (i : Fin m) :
    ((C.seats d).pool i).card * g.inverse b ≤ g.selectionCap := (C.stock d hg i).ticket

theorem weight : j.ChoiceWeight (g.inverse b) (C.seats d) (C.lane.gain g j Y d) := by
  refine ⟨fun _ ↦ flag_nn _,fun _ ↦ flag_le _,?_⟩
  intro y hy i
  have he : C.lane.chosen g j Y d y := of_not_not fun hh ↦ hy (flag_no hh)
  exact (C.stock d he i).funded

theorem pick (r : (C.seats d).Pick) (i : Fin m) :
    siteRadius b.side (meshSite (Y ((C.seats d).take r i)) - meshSite (d.inner C.lane i)) ≤
      g.radius := in_bin.mp ((C.seats d).belongs r i)

theorem before (r : (C.seats d).Pick) (i : Fin (m+1)) :
    siteRadius b.side (meshSite (Function.update Y C.tag C.dest ((C.seats d).entries r i))
      - meshSite (d.cell C.lane i.val)) ≤ g.radius := by
  induction i using Fin.cases
  · rw [Seats.at_zero,Fin.val_zero,Detour.cell_entry]
    change siteRadius b.side (meshSite (Function.update Y C.tag C.dest C.tag) - _) ≤ _
    rw [Function.update_self]
    exact C.start
  rename_i i
  rw [Seats.at_succ,Function.update_of_ne (show (C.seats d).take r i ≠ C.tag from
    (C.seats d).other r i)]
  exact C.pick d r i

end Crossing
end PathGrid

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] {g : Gate} {Y : j.Point}
    (C : j.Crossing g Y n m) (d : Detour n m)

theorem after (r : (C.seats d).Pick) (i : Fin (m+1)) :
    siteRadius b.side (meshSite (Y ((C.seats d).shift r ((C.seats d).entries r i)))
      - meshSite (d.cell C.lane (i.val+1))) ≤ g.radius := by
  induction i using Fin.lastCases
  · rw [Seats.next_last,Fin.val_last,Detour.cell_exit]
    exact in_bin.mp C.finish
  rename_i i
  rw [Seats.next_entry]
  exact C.pick d r i

theorem adj [NeZero m] (r : (C.seats d).Pick) :
    j.adjacent Y ((C.seats d).relay r) C.dest g.tube := by
  intro k hk
  obtain ⟨i,rfl⟩ := ((C.seats d).mem_iff r k).mp hk
  exact (C.grid.step (C.before d r i) (C.after d r i)
    (d.cell_step C.lane i.val (Nat.le_of_lt_succ i.isLt))).flip

end PathGrid.Crossing

end CoulombBEC
