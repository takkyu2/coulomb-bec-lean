module

public import CoulombBEC.ClearedJet

/-!
# Simultaneous stability of the actual fields at finite particle number
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {δ : ℝ} {G : VectorWave b.N} {ψ : Amp b.N}

namespace WaveFrame
variable (A : WaveFrame b.side ψ)

theorem stable_motion (R : ℝ) (p : Wave) :
    StableBand b R p (fun ε ↦ A.transportVector (flowJet b R p ε)) := by
  intro X ε δ he hd hx hy a
  have h : Cleared b ε δ X := ⟨he.small,hd.small,hx,hy⟩
  simp only [transportVector,Pi.mul_apply,(h.flow_eq he hd a).eq_of_nhds]

theorem stable_response (G : VectorWave b.N) (R : ℝ) (p : Wave) :
    StableBand b R p (A.correctedField (physicalFamily b R p G) (spinJet b R p) p) := by
  intro X ε δ he hd hx hy a
  have h : Cleared b ε δ X := ⟨he.small,hd.small,hx,hy⟩
  have h₁ (c) := (h.force_eq R c).eq_of_nhds
  have h₂ (c k) := (h.d_eq he hd c k).eq_of_nhds
  have h₃ := (pD_congr (h.scalar_eq he hd) b.side a).eq_of_nhds
  have h₄ := (pD_congr (h.drag_eq he hd G) b.side a).eq_of_nhds
  have h₅ (c) := (h.matrix_eq R p a c).eq_of_nhds
  have h₆ (c) := (pD_congr (h.matrix_eq R p a c) b.side c).eq_of_nhds
  simp only [correctedField,physicalFamily,remainderField,rawField,transportField,
    curlField,StrainJet.twist,SkewJet.div,spinJet_eq he.toCutBand,spinJet_eq hd.toCutBand,
    CutBand.circulation,skewField,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,
    Pi.sub_apply,Pi.mul_apply,h.kinetic_eq he hd,h.slope_eq,h.vector_eq,h₁,h₂,h₃,h₄,h₅,h₆]

end WaveFrame

end CoulombBEC
