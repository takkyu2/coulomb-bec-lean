module

public import CoulombBEC.TurnField

/-!
# Support and off-diagonal identities for individual ordered pairs
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

theorem pD_off {F : FieldFn N} (he : F =ᶠ[𝓝 X] 0) (ℓ : ℝ) (a : Axis N) :
    pD ℓ a F =ᶠ[𝓝 X] 0 := by
  simpa only [pD_zero] using pD_congr he ℓ a

namespace CutBand
variable (h : CutBand ℓ R ε)
include h

theorem axis_off (hx : sep ℓ i j X ∉ Set.Icc (ε/2) R) (a : Three) :
    forceAxis ℓ R ε i j a =ᶠ[𝓝 X] 0 := by
  refine pD_off ?_ _ _
  filter_upwards [h.band_off hx] with Y hy
  simp [complexifyField,hy]

theorem proj_off (hx : sep ℓ i j X ∉ Set.Icc (ε/2) R) (p : Wave) :
    forceProj ℓ R ε p i j =ᶠ[𝓝 X] 0 := by
  filter_upwards [eventually_all.mpr (h.axis_off hx)] with Y hy
  simp [forceProj,Finset.sum_apply,hy]

theorem turn_off (hx : sep ℓ i j X ∉ Set.Icc (ε/2) R) (p : Wave) (a c : Three) :
    turnField ℓ R ε p i j a c =ᶠ[𝓝 X] 0 := by
  filter_upwards [h.curl_off hx p a c] with Y hy
  simp [turnField,complexifyField,hy]

theorem raw_off (hx : sep ℓ i j X ∉ Set.Icc (ε/2) R) (p : Wave) (a : Three) :
    rawTurn ℓ R ε p i j a X = 0 := by
  have ht (c : Three) : pD ℓ (i,c) (turnField ℓ R ε p i j a c) X = 0 :=
    (pD_off (h.turn_off hx p a c) ℓ (i,c)).eq_of_nhds
  have hd : pD ℓ (i,a) (forceProj ℓ R ε p i j) X = 0 :=
    (pD_off (h.proj_off hx p) ℓ (i,a)).eq_of_nhds
  simp [rawTurn,rawPair,turnDiv,Finset.sum_apply,ht,hd,(h.proj_off hx p).eq_of_nhds]

end CutBand

end CoulombBEC
