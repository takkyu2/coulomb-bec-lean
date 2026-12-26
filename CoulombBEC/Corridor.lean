module

public import CoulombBEC.CrossingSquare

/-!
# Two reference lanes and the common physical measure of their separation
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

def sides {α : Type} (x y : α) : Bool → α
  | false => x
  | true => y

abbrev Rides (n m : ℕ) := Detour n m × Detour n m

def Detour.flat {n : ℕ} (m : ℕ) (hn : 2 ≤ n) : Detour n m :=
  ⟨fun _ ↦ ⟨0,by omega⟩,⟨fun _ ↦ ⟨by simp,by simp⟩,rfl,rfl,fun _ ↦ by dsimp; omega⟩⟩

structure Corridor (g : Gate) (b : Box) (n m : ℕ) [NeZero n] where
  grid : g.Grid b n
  one : Lane n m
  two : Lane n m

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

def screen := Lane.screen (sides C.one C.two)
def watch (j : PathGrid b τ) := C.screen.real g j
def test (j : PathGrid b τ) (Y : j.Point) := C.screen.test g j Y

include C in
theorem large : 2 ≤ n := by have := C.one.size; omega

def flat := Detour.flat m C.large

def left (d : Detour n m) := d.curve C.grid C.one
def right (d : Detour n m) := d.curve C.grid C.two

def sep (r : Rides n m) := (C.left r.1).sep (C.right r.2)
def cost (r : Rides n m) := (C.left r.1).score (C.right r.2)
def band (r : Rides n m) := (C.left r.1).band (C.right r.2) g.fringe

def still : Rides n m := (C.flat,C.flat)

def reference := C.cost C.still

theorem sep_nn (r : Rides n m) (i : ℕ) : 0 ≤ C.sep r i := Curve.sep_nn ..
theorem cost_pos (r : Rides n m) : 0 < C.cost r := Curve.score_pos ..
theorem reference_pos : 0 < C.reference := C.cost_pos _

theorem stay (L : Lane n m) (i : ℕ) :
    (C.flat.curve C.grid L).loc i = meshSite (L.lifted i 0) := by
  change meshSite (L.lifted i (C.flat.rise i)) = _
  have he : C.flat.rise i = 0 := by rw [Detour.rise]; split <;> rfl
  rw [he]

theorem end_fixed (r : Rides n m) :
    (C.left r.1).endGap (C.right r.2) =
      (C.left C.still.1).endGap (C.right C.still.2) := by
  simp only [Curve.endGap,Curve.gap,left,right,Detour.curve,Detour.cell_entry,Detour.cell_exit]

theorem sep_fixed (r : Rides n m) (i : ℕ) (h : i = 0 ∨ i = m+1) :
    C.sep r i = C.sep C.still i := by
  unfold sep
  rcases h with rfl | rfl
  · rw [Curve.sep_start,Curve.sep_start,C.end_fixed]
  rw [Curve.sep_end,Curve.sep_end,C.end_fixed]

end Corridor

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n]
    {g : Gate} {Y : j.Point} (C D : j.Crossing g Y n m)

def corridor : Corridor g b n m := ⟨C.grid,C.lane,D.lane⟩

end PathGrid.Crossing

end CoulombBEC
