module

public import CoulombBEC.PhysicalAnnulus

/-!
# All contributions to the weak spectral residual, with the point-core subtraction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {G : VectorWave b.N} {ψ : Amp b.N}

namespace WaveFrame
variable (A : WaveFrame b.side ψ)

def mechanicalField (R : ℝ) (p : Wave) (ε : ℝ) (F : VectorWave b.N) : VectorWave b.N :=
  fun a ↦ (flowJet b R p ε).mechanical F a * A.val

def nearMechanical (R : ℝ) (p : Wave) (ε : ℝ) :=
  A.mechanicalField R p ε (shortForce b R ε)

def farMechanical (R : ℝ) (p : Wave) (G : VectorWave b.N) (ε : ℝ) :=
  A.mechanicalField R p ε G

theorem physical_split (hg : ForceLaw b R G) (h : SmallBand b.side R ε p) :
    A.correctedField (physicalFamily b R p G) (spinJet b R p) p ε =
      ((fun a ↦ shortResidual b R p ε a * A.val) -
        (2:ℂ) • (A.spinVelocity R p ε + A.kineticField (flowJet b R p ε))) +
      (2:ℂ) • (A.nearMechanical R p ε + A.farMechanical R p G ε) := by
  funext a X
  have he := (flowJet b R p ε).mechanical_identity (h.force_smooth.add hg.smooth) a
  rw [StrainJet.mechanical_add _ h.force_smooth hg.smooth] at he
  have hd (c) : (spinJet b R p ε).val a c = spinMatrix b R ε p a c := by
    rw [spinJet_eq h.toCutBand]
    rfl
  simp only [correctedField,physicalFamily,remainderField,curlField,transportField,
    nearMechanical,farMechanical,mechanicalField,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Pi.mul_apply,h.raw_residual,spinVelocity,hd]
  have hh := congrFun he X
  simp only [Pi.add_apply] at hh
  linear_combination -2 * A.val X * hh

end WaveFrame

end CoulombBEC
