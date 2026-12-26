module

public import CoulombBEC.FreeTrack
public import CoulombBEC.DriftEntropy

/-!
# Disintegration into a grid endpoint and the relative labelled tracks
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E : ℝ}

namespace PathGrid

variable (j : PathGrid b τ)

abbrev Vertex := Cell j.m.val
abbrev Track := Fin (j.n+1) → j.Vertex
abbrev Tracks := Fin b.N → j.Track

def single (v : j.Track) := freeTrack b.side j.s j.m v
def row (E : ℝ) (z : j.Point) (x : j.Tracks) := j.weight E (bringHome z x)
def atEnd (E : ℝ) (z : j.Point) := 𝔼 x, j.row E z x
def fullFree := 𝔼 x : j.Tracks, ∏ i, j.single (x i)
def expense (E : ℝ) (ζ : j.Track → ℝ) (z : j.Point) (i : Fin b.N) :=
  driftCost (j.row E z) ζ i

theorem split_avg (E : ℝ) (G : j.Path → ℝ) :
    j.average E G = 𝔼 z, 𝔼 x, j.row E z x * G (bringHome z x) :=
  avg_trails (fun y ↦ j.weight E y * G y)

theorem free_split (z : j.Point) (x : j.Tracks) :
    j.comparison (bringHome z x) = j.u z^2 * ∏ i, j.single (x i) := by
  rw [comparison,finish,home_last,freePath]
  simp_rw [grid_free_formula,home_eq,add_sub_add_right_eq_sub]
  rw [Finset.prod_comm]
  rfl

theorem fullFree_eq : j.fullFree = (stepMass b.side j.s j.m ^ (j.n+1))^b.N := by
  have he := avg_independent_prod (fun _ : Fin b.N ↦ j.single)
  rw [fullFree,he,prod_const,card_univ,Fintype.card_fin]
  exact congrArg (· ^ b.N) (freeTrack_mass b.side j.s j.m (j.n+1))

theorem single_pos (hτ : 0 < τ) (x : j.Track) : 0 < j.single x :=
  freeTrack_pos b.side_pos (j.step_pos hτ) _ _

theorem Valid.row_pos {j : PathGrid b τ} (h : j.Valid E) (hτ : 0 < τ) (z : j.Point)
    (x : j.Tracks) : 0 < j.row E z x := h.positive hτ _

theorem cost_split (E : ℝ) :
    j.pathCost E = 𝔼 z, 𝔼 x, j.row E z x *
      log (j.row E z x / (j.u z^2 * ∏ i, j.single (x i))) := by
  rw [pathCost,j.split_avg]
  simp_rw [j.free_split]
  rfl

theorem total_end (E : ℝ) : (𝔼 z, j.atEnd E z) = 𝔼 y, j.weight E y :=
  (avg_trails (j.weight E)).symm

end PathGrid

end CoulombBEC
