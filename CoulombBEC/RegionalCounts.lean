module

public import CoulombBEC.PointObservables

/-!
# Selected physical balls and particle counts with the nearest periodic image
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ}

def disjointRegions (ℓ R : ℝ) (t : Finset (UnitAddTorus (Fin 3))) :=
  ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (↑(2:ℕ):ℝ) * R < imageRadius ℓ (siteDelta x y)

def particleCount (ℓ R : ℝ) (t : Finset (UnitAddTorus (Fin 3)))
    (X : UnitAddTorus (Axis N)) : ℝ :=
  ∑ z ∈ t, ∑ i : Fin N, if imageRadius ℓ (siteDelta (fun a ↦ X (i,a)) z) ≤ R then (1:ℝ) else 0

end CoulombBEC
