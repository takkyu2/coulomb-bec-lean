module

public import CoulombBEC.PhysicalEvents
public import CoulombBEC.ShortPotential

/-!
# Local counts, truncated electric incidence and the spectral cost of a physical core
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory

namespace CoulombBEC

variable {N : ℕ}

def cellDiv (ℓ : ℝ) := 128 * ⌈ℓ⌉₊
abbrev CellIndex (ℓ : ℝ) := Fin 3 → Fin (cellDiv ℓ)
def cellPoint {ℓ : ℝ} (j : CellIndex ℓ) : UnitAddTorus (Fin 3) :=
  fun a ↦ (((j a).val / (cellDiv ℓ : ℝ) : ℝ) : UnitAddCircle)

def meanAt (F : UnitAddTorus (Axis N) → ℂ) (H : UnitAddTorus (Axis N) → ℝ) :=
  ∫ X, H X * ‖F X‖^2 ∂boxHaar N

def finiteWave (s : Finset (Config N)) (c : Config N → ℝ) (X : UnitAddTorus (Axis N)) :=
  ∑ q ∈ s, (c q : ℂ) * ∏ i : Axis N, fourier (-q i.1 i.2) (X i)

def testEnergy (ℓ : ℝ) (s : Finset (Config N)) (c : Config N → ℝ)
    (X : UnitAddTorus (Axis N)) :=
  ∑ i : Axis N, ‖finiteWave s (fun q ↦ c q * component ℓ q i) X‖^2


def annulusLoad (b : Box) (δ R : ℝ) (X : UnitAddTorus (Axis b.N)) :=
  ∑ i : Fin b.N, ((∑ j ∈ univ.erase i, (Set.Ioc δ R).indicator
    (fun r ↦ (r^2)⁻¹) (separation b.side i j X)) / b.density)^2

def radialWeight (χ : ℝ → ℝ) (ℓ R : ℝ) (q : Wave) :=
  if q = 0 then 0 else (∫ x : Space, cos (∑ i, x i * (point (mesh ℓ) q) i) *
    (χ (R⁻¹ * ‖x‖) / ‖x‖)) / ((↑(4:ℕ):ℝ)*π)

def radialLine (χ : ℝ → ℝ) (b : Box) (R : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  ∑' q, radialWeight χ b.side R q / ((↑(4:ℕ):ℝ)*b.N) *
    ((↑(4:ℕ):ℝ) * (pairs z (longitudinalStress b.side p ψ) q -
      pairs ψ (longitudinalStress b.side (-p) z) q) + gap b ψ z *
        (pairs (current b.side p ψ) z q + pairs ψ (current b.side (-p) z) q))

def radialCost (χ : ℝ → ℝ) (b : Box) (R : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  radialLine χ b R p ψ z ^ 2 / gap b ψ z / (gap b ψ z + peak b.side p)^2

end CoulombBEC
