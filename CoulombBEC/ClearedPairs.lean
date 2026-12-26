module

public import CoulombBEC.PhysicalAnnulus

/-!
# Local agreement of all multipliers with two sufficiently small inner radii
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {δ : ℝ} {G : VectorWave b.N}

structure Cleared (b : Box) (ε δ : ℝ) (X : Torus b.N) : Prop where
  e : 0 < ε
  d : 0 < δ
  left : Clearance b.side ε X
  right : Clearance b.side δ X

namespace Cleared
variable (h : Cleared b ε δ X)
include h

theorem around : ∀ᶠ Y in 𝓝 X, Cleared b ε δ Y := by
  filter_upwards [h.left.around,h.right.around] with Y hy hz
  exact ⟨h.e,h.d,hy,hz⟩

theorem green_eq (R : ℝ) (i j : Fin b.N) : bandGreen b.side R ε i j X =
    bandGreen b.side R δ i j X := by
  by_cases hn : i = j
  · simp [bandGreen,sep,relativeSite,hn]
  rw [bandGreen,bandGreen,cut_zero h.e (h.left.interior h.e hn).le,
    cut_zero h.d (h.right.interior h.d hn).le]

theorem gate_eq (i j : Fin b.N) : gate b.side (ε/2) i j X = gate b.side (δ/2) i j X := by
  simp only [gate,Function.comp_apply,h.left.unmask b.side_pos h.e,
    h.right.unmask b.side_pos h.d]

theorem axis_eq (R : ℝ) (i j : Fin b.N) (a : Three) :
    forceAxis b.side R ε i j a =ᶠ[𝓝 X] forceAxis b.side R δ i j a := by
  refine pD_congr ?_ _ _
  filter_upwards [h.around] with Y hy
  simp only [complexifyField,hy.green_eq R i j]

theorem force_eq (R : ℝ) (a : Axis b.N) :
    shortForce b R ε a =ᶠ[𝓝 X] shortForce b R δ a := by
  filter_upwards [eventually_all.mpr fun j ↦ h.axis_eq R a.1 j a.2] with Y hy
  simp only [shortForce,Pi.smul_apply,Finset.sum_apply,hy]

theorem matrix_eq (R : ℝ) (p : Wave) (a c : Axis b.N) :
    spinMatrix b R ε p a c =ᶠ[𝓝 X] spinMatrix b R δ p a c := by
  filter_upwards [h.around] with Y hy
  simp only [spinMatrix]
  split
  · simp only [Pi.smul_apply,turnField,complexifyField,Finset.sum_apply,curlProfile,
      Pi.mul_apply,hy.green_eq]
  rfl

theorem flow_eq (he : SmallBand b.side R ε p) (hd : SmallBand b.side R δ p) (a : Axis b.N) :
    (flowJet b R p ε).val a =ᶠ[𝓝 X] (flowJet b R p δ).val a := by
  rw [flowJet_eq he,flowJet_eq hd]
  filter_upwards [h.around] with Y hy
  simp only [closeJet,combinePairs,StrainJet.combine,vectorJet,Finset.sum_apply,closeFlow,
    opposite,flowPart,driftProfile,complexifyField,Pi.mul_apply,Pi.smul_apply,hy.green_eq,hy.gate_eq]

end Cleared

end CoulombBEC
