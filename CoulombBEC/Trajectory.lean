module

public import CoulombBEC.RegionalCounts
public import CoulombBEC.PointObservables
public import CoulombBEC.PhysicalEvents

/-!
# A canonical finite-time density and particle count with explicit radii
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

def trajectoryWeight (b : Box) (G : UnitAddTorus (Fin 3) → ℝ)
    (K : ℝ → UnitAddTorus (Fin 3) → ℝ) (E s : ℝ) (F : UnitAddTorus (Axis b.N) → ℂ)
    {n : ℕ} (X : Fin (n+2) → UnitAddTorus (Axis b.N)) :=
  ((∏ i : Fin n, Real.exp (s*(E - pointPotential b G (X i.castSucc.succ)))) *
   (∏ i : Fin (n+1), ∏ k : Fin b.N, K s (siteDelta (fun a ↦ X i.succ (k,a))
      (fun a ↦ X i.castSucc (k,a))))) *
   (‖F (X 0)‖ * ‖F (X (Fin.last (n+1)))‖)

def confinedCount (b : Box) (R : ℝ) (z : UnitAddTorus (Fin 3))
    {n : ℕ} (X : Fin (n+2) → UnitAddTorus (Axis b.N)) :=
  ∑ k : Fin b.N, if imageRadius b.side (siteDelta (fun a ↦ X (Fin.last (n+1)) (k,a)) z) ≤ R ∧
    (∀ i, imageRadius b.side (siteDelta (fun a ↦ X i (k,a))
      (fun a ↦ X (Fin.last (n+1)) (k,a))) ≤
      1 / (↑(4:ℕ):ℝ)) then (1:ℝ) else 0

end CoulombBEC
