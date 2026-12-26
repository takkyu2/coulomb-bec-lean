module

public import CoulombBEC.PhysicalEvents

/-!
# Canonical observables for the Green equation and velocity-weighted local incidence
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

open Real MeasureTheory
open scoped ENNReal

def imageRadius (ℓ : ℝ) (z : UnitAddTorus (Fin 3)) :=
  ℓ * ‖(WithLp.toLp (↑(2:ℕ):ℝ≥0∞) z : PiLp (↑(2:ℕ):ℝ≥0∞) fun _ : Fin 3 ↦ UnitAddCircle)‖

def shortLoad (b : Box) (R : ℝ) (i : Fin b.N) (X : UnitAddTorus (Axis b.N)) :=
  (∑ j ∈ univ.erase i, (Set.Ioc 0 R).indicator
    (fun r ↦ r / r^2) (separation b.side i j X)) / b.density

def velocityWeight (b : Box) (R : ℝ)
    (D : Axis b.N → UnitAddTorus (Axis b.N) → ℂ) (j : Axis b.N) (X : UnitAddTorus (Axis b.N)) :=
  shortLoad b R j.1 X ^ 2 * ‖D j X‖^2

end CoulombBEC
