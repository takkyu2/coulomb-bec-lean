module

public import CoulombBEC.FaceSlack

/-!
# One open transfer between two cell profiles
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

structure Transit (j : PathGrid b τ) (g : Gate) (K : ℝ) (n m : ℕ) [NeZero n] where
  grid : g.Grid b n
  lane : Lane n m
  start : j.Vertex → ℝ
  finish : j.Vertex → ℝ
  input : j.Face g K (meshSite lane.entry) start
  output : j.Face g K (meshSite lane.exitCell) finish

namespace Transit

open Turn

variable {g : Gate} {K : ℝ} {n m : ℕ} [NeZero n] {Y : j.Point}
    {p q : Move b.N j.Vertex} {x : j.Tracks} (P Q : j.Transit g K n m)

def fee : Kernel b.N j.Vertex := Turn.toll P.start P.finish
def stop := meshSite (P.lane.lifted m 0)
def spare : Kernel b.N j.Vertex := Turn.toll P.start (j.coverWeight g Q.stop)
def cap : Kernel b.N j.Vertex := limited P.start P.finish (buffer g K)
def reserve : Kernel b.N j.Vertex := limited P.start (j.coverWeight g Q.stop) (buffer g K)
def pair : Corridor g b n m := ⟨P.grid,P.lane,Q.lane⟩

theorem fee_nn (Y : j.Point) (p : Move b.N j.Vertex) : 0 ≤ P.fee Y p :=
  Turn.toll_nn P.input.nn P.output.nn Y p

theorem source (h : P.fee Y p ≠ 0) :
    siteRadius b.side (meshSite p.2 - meshSite P.lane.entry) ≤ g.radius :=
  P.input.inside (right_ne_zero_of_mul h)

theorem target (h : P.fee Y p ≠ 0) :
    p.1 ∈ j.binAt Y g.radius (meshSite P.lane.exitCell) :=
  P.output.active (left_ne_zero_of_mul h)

def crossing (h : P.fee Y p ≠ 0) : j.Crossing g Y n m :=
  ⟨P.grid,P.lane,p.1,p.2,P.source h,P.target h⟩

def ready (Y : j.Point) :=
  j.stableBin g Y (meshSite P.lane.entry) ∧
  j.stableBin g Y (meshSite P.lane.exitCell) ∧ j.stableBin g Y P.stop

variable [NeZero m]

def term (E : ℝ) (Y : j.Point) (p : Move b.N j.Vertex) (x : j.Tracks) :=
  if h : P.fee Y p ≠ 0 then P.fee Y p * (P.crossing h).score E x else 0

def sample (E : ℝ) (Y : j.Point) (x : j.Tracks) := 𝔼 p, P.term E Y p x

theorem term_nn (hτ : 0 < τ) (E : ℝ) (Y : j.Point) (p : Move b.N j.Vertex) (x : j.Tracks) :
    0 ≤ P.term E Y p x := by
  rw [term]
  split
  · exact mul_nonneg (P.fee_nn ..) (Crossing.score_nn (P.crossing (by assumption)) hτ E x)
  exact le_rfl

end Transit

end PathGrid

end CoulombBEC
