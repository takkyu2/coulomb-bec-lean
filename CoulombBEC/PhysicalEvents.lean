module

public import CoulombBEC.Definitions

/-!
# Probability Haar measure, canonical position amplitude and physical ball events
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Real
open scoped ENNReal

namespace CoulombBEC

variable {N : ℕ}

def boxHaar (N : ℕ) : Measure (UnitAddTorus (Axis N)) :=
  Measure.pi fun _ ↦ AddCircle.haarAddCircle

def represents (u : State N) (F : UnitAddTorus (Axis N) → ℂ) :=
  MemLp F (↑(2:ℕ):ℝ≥0∞) (boxHaar N) ∧ ∀ k : Config N, u k =
    ∫ X, (∏ a : Axis N, fourier (-k a.1 a.2) (X a)) * F X ∂boxHaar N

def inBall (ℓ : ℝ) : Set (UnitAddTorus (Fin 3)) :=
  (fun y : Space ↦ fun a ↦ ((y a / ℓ : ℝ) : UnitAddCircle)) ''
    Metric.closedBall 0 (1 / ((↑(8:ℕ):ℝ) * π))

def hits (ℓ : ℝ) (z : UnitAddTorus (Fin 3)) (X : UnitAddTorus (Axis N)) :=
  ∑ i : Fin N, (inBall ℓ).indicator (fun _ ↦ (1:ℝ)) (fun a ↦ X (i,a) - z a)

def restrictedTo (I : Finset (Fin N)) (A : Set (UnitAddTorus (Axis N))) :=
  ∀ X Y : UnitAddTorus (Axis N), (∀ i ∈ I, ∀ a, X (i,a) = Y (i,a)) → (X ∈ A ↔ Y ∈ A)

def separation (ℓ : ℝ) (i j : Fin N) (X : UnitAddTorus (Axis N)) :=
  ℓ * ‖(WithLp.toLp (↑(2:ℕ):ℝ≥0∞) (fun a ↦ X (i,a) - X (j,a)) : PiLp (↑(2:ℕ):ℝ≥0∞) fun _ : Fin 3 ↦ UnitAddCircle)‖

def pointPotential (b : Box) (G : UnitAddTorus (Fin 3) → ℝ) (X : UnitAddTorus (Axis b.N)) :=
  ((↑(4:ℕ):ℝ)*b.density)⁻¹ *
    ∑ i : Fin b.N, ∑ j ∈ univ.erase i, G (fun a ↦ X (i,a) - X (j,a))

def siteDelta (x y : UnitAddTorus (Fin 3)) := x - y

end CoulombBEC
