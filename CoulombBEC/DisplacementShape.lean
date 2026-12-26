module

public import CoulombBEC.PairWeights

/-!
# An angular Coulomb displacement and its skew correction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {N : ℕ} {x : ScalePoint N} {ℓ R δ ε σ : ℝ} {p : Wave} {i j : Fin N} {X : Torus N}

def pairFactor (b : Box) := 1 / (8*π*b.density)

theorem pairFactor_pos (b : Box) : 0 < pairFactor b := by
  have := b.density_pos
  unfold pairFactor
  positivity

structure SmallBand (ℓ R ε : ℝ) (p : Wave) : Prop extends CutBand ℓ R ε where
  strict : R < ℓ/8
  phase : R * radius ℓ p ≤ 1

def driftProfile (ℓ δ ε : ℝ) (p : Wave) (i j : Fin N) (a : Three) :=
  (pairCoord ℓ i j a * (pairArgument ℓ p i j * pairArgument ℓ p i j)) * bandGreen ℓ δ ε i j

def turnProfile (ℓ : ℝ) (p : Wave) (i j : Fin N) (a c : Three) :=
  waveCoord ℓ p a • pairCoord ℓ i j c + (-waveCoord ℓ p c) • pairCoord ℓ i j a

def curlProfile (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (a c : Three) :=
  (turnProfile ℓ p i j a c * pairArgument ℓ p i j) *
    ((bandGreen ℓ R ε i j * bandGreen ℓ R ε i j) * bandGreen ℓ R ε i j)

theorem curlProfile_swap (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (a c : Three) :
    curlProfile ℓ R ε p i j c a = -curlProfile ℓ R ε p i j a c := by
  funext X
  simp only [curlProfile,turnProfile,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

namespace CutBand
variable (h : CutBand ℓ R ε)
include h

theorem drift_smooth (p : Wave) (i j : Fin N) (a : Three) :
    BoxSmooth ℓ (driftProfile ℓ R ε p i j a) := by
  have hu := pairArgument_smooth h.side p i j
  exact ((pairCoord_smooth h.side i j a).mul (hu.mul hu)).mul (h.smooth _ _)

theorem curl_smooth (p : Wave) (i j : Fin N) (a c : Three) :
    BoxSmooth ℓ (curlProfile ℓ R ε p i j a c) := by
  have hg := h.smooth i j
  have ht : BoxSmooth ℓ (turnProfile ℓ p i j a c) :=
    ((pairCoord_smooth h.side i j c).scale _).add ((pairCoord_smooth h.side i j a).scale _)
  exact (ht.mul (pairArgument_smooth h.side p i j)).mul ((hg.mul hg).mul hg)

theorem drift_off (hx : sep ℓ i j X ∉ Set.Icc (ε/2) R) (p : Wave) (a : Three) :
    driftProfile ℓ R ε p i j a =ᶠ[𝓝 X] 0 := by
  filter_upwards [h.band_off hx] with Y hy
  simp only [driftProfile,Pi.mul_apply,hy,Pi.zero_apply,mul_zero]

theorem curl_off (hx : sep ℓ i j X ∉ Set.Icc (ε/2) R) (p : Wave) (a c : Three) :
    curlProfile ℓ R ε p i j a c =ᶠ[𝓝 X] 0 := by
  filter_upwards [h.band_off hx] with Y hy
  simp only [curlProfile,Pi.mul_apply,hy,Pi.zero_apply,mul_zero]

end CutBand

end CoulombBEC
