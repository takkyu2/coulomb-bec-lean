module

public import CoulombBEC.ScreenedRoutes

/-!
# Two arrays of cell profiles and their averaged endpoints
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

open Sway

structure Slabs (j : PathGrid b τ) (g : Gate) (K : ℝ)
    {n m k : ℕ} [NeZero n] (P : Frame n m k) where
  grid : g.Grid b n
  left : Sway.Square k → j.Vertex → ℝ
  right : Sway.Square k → j.Vertex → ℝ
  start : ∀ z, j.Face g K (meshSite (Frame.origin (n:=n) z)) (left z)
  finish : ∀ z, j.Face g K (meshSite (P.terminal z)) (right z)

namespace Slabs

open Turn

variable {g : Gate} {K : ℝ} {n m k : ℕ} [NeZero n] {P : Frame n m k} (A : j.Slabs g K P)

def transit (p : Pick m k) : j.Transit g K n m where
  grid := A.grid
  lane := P.lane p
  start := A.left p.1.1
  finish := A.right p.1.2
  input := by rw [P.entry]; exact A.start p.1.1
  output := by rw [P.exit]; exact A.finish p.1.2

def input (a : j.Vertex) := 𝔼 z, A.left z a
def output (a : j.Vertex) := 𝔼 z, A.right z a
def rate : Kernel b.N j.Vertex := Turn.toll A.input A.output

theorem input_nn (a : j.Vertex) : 0 ≤ A.input a :=
  Finset.expect_nonneg fun z _ ↦ (A.start z).nn a

theorem output_nn (a : j.Vertex) : 0 ≤ A.output a :=
  Finset.expect_nonneg fun z _ ↦ (A.finish z).nn a

theorem rate_nn (Y : j.Point) (p : Move b.N j.Vertex) : 0 ≤ A.rate Y p :=
  Turn.toll_nn A.input_nn A.output_nn Y p

theorem avg_fee (Y : j.Point) (p : Move b.N j.Vertex) :
    (𝔼 z, (A.transit z).fee Y p) = A.rate Y p := by
  rw [avg_pair]
  simp only [Transit.fee,transit,Turn.toll,Finset.expect_const univ_nonempty]
  rw [avg_pair,rate,Turn.toll,input,output,mul_expect]
  exact expect_congr rfl fun z _ ↦
    (expect_mul univ (fun a ↦ A.right a (Y p.1)) (A.left z p.2)).symm

end Slabs

end PathGrid

end CoulombBEC
