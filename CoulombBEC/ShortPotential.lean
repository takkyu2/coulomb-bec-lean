module

public import CoulombBEC.Definitions

/-!
# The remaining source uses just the capped multiplier min(1/t,1/P²) at nonzero transfer
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ}

/-- One fourth of the kinetic stress, written in divergence form. -/
def longitudinalStress (ℓ : ℝ) (p : Wave) (f : Amp N) : Amp N :=
  fun x ↦ ∑ j, twiceDot ℓ p (x j)/(↑(2:ℕ) : ℝ) *
    (twiceDot ℓ p ((x - kick j p) j)/(↑(2:ℕ) : ℝ) * f (x - kick j p))

/-- The residual in the commutator, expressed entirely through the short part of the
Coulomb potential. The multiplier at zero is set to zero by the definition of green. -/
def collisionSource (b : Box) (P : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  ∑' q, green b.side q * min 1 (energy b.side q / P^2) / ((↑(4:ℕ) : ℝ)*b.N) *
    ((↑(4:ℕ) : ℝ) * (pairs z (longitudinalStress b.side p ψ) q - pairs ψ (longitudinalStress b.side (-p) z) q) +
      gap b ψ z * (pairs (current b.side p ψ) z q + pairs ψ (current b.side (-p) z) q))

/-- The spectral weight is zero on the elastic sector. -/
def collisionTerm (b : Box) (P : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  collisionSource b P p ψ z ^ 2 / gap b ψ z / (gap b ψ z + peak b.side p)^2

def collisionSum (b : Box) (P : ℝ) (p : Wave) (ψ : Amp b.N) (S : Set (Amp b.N)) :=
  ∑' i : S, collisionTerm b P p ψ i.val

def coreConstant :=
  (↑(128:ℕ) : ℝ) * ((↑(20:ℕ) : ℝ) * hessianConstant + staticConstant +
    electricCost (↑(2:ℕ) : ℝ)/(↑(4:ℕ) : ℝ)) + (↑(2:ℕ) : ℝ) * forceConstant

end CoulombBEC
