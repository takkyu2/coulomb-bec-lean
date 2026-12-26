module

public import CoulombBEC.ClearedPairs
public import CoulombBEC.PhysicalSplit

/-!
# Stability of fields and the third order component of the kinetic commutator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {δ : ℝ} {G : VectorWave b.N} {ψ : Amp b.N}

namespace Cleared
variable (h : Cleared b ε δ X) (he : SmallBand b.side R ε p) (hd : SmallBand b.side R δ p)
include h

theorem slope_eq (R : ℝ) (p : Wave) (a : Axis b.N) :
    shortSlope b R ε p a X = shortSlope b R δ p a X := by
  refine (pD_congr ?_ b.side a).eq_of_nhds
  filter_upwards [eventually_all.mpr (h.force_eq R)] with Y hy
  simp only [planeScalar,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,hy]

theorem vector_eq (R : ℝ) (p : Wave) (a : Axis b.N) :
    planeVector b.side p (shortForce b R ε) a X =
      planeVector b.side p (shortForce b R δ) a X := by
  have ht (c) := (h.force_eq R c).eq_of_nhds
  simp only [planeVector,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,ht]

include he hd

theorem d_eq (a c : Axis b.N) :
    (flowJet b R p ε).d a c =ᶠ[𝓝 X] (flowJet b R p δ).d a c := by
  rw [StrainJet.slope_eq,StrainJet.slope_eq]
  exact pD_congr (h.flow_eq he hd a) _ _

theorem dd_eq (a c k : Axis b.N) :
    (flowJet b R p ε).dd a c k =ᶠ[𝓝 X] (flowJet b R p δ).dd a c k := by
  rw [StrainJet.second_eq,StrainJet.second_eq]
  exact pD_congr (pD_congr (h.flow_eq he hd a) _ _) _ _

theorem ddd_eq (a c k : Axis b.N) :
    (flowJet b R p ε).ddd a c k =ᶠ[𝓝 X] (flowJet b R p δ).ddd a c k := by
  rw [← ((flowJet b R p ε).third a c k).pD_eq,← ((flowJet b R p δ).third a c k).pD_eq]
  exact pD_congr (h.dd_eq he hd a c k) _ _

theorem scalar_eq :
    (flowJet b R p ε).scalar =ᶠ[𝓝 X] (flowJet b R p δ).scalar :=
  sum_locally fun a _ ↦ sum_locally fun k _ ↦ h.ddd_eq he hd a a k

theorem kinetic_eq (A : WaveFrame b.side ψ) (a : Axis b.N) :
    A.kineticField (flowJet b R p ε) a X = A.kineticField (flowJet b R p δ) a X := by
  have hu (a c k) := (h.dd_eq he hd a c k).eq_of_nhds
  have hv (a c k) := (h.ddd_eq he hd a c k).eq_of_nhds
  simp only [WaveFrame.kineticField,WaveFrame.strainPiece,WaveFrame.strainRow,
    WaveFrame.strainLog,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,
    Pi.sub_apply,hu,hv]

omit he hd in
theorem total_eq (a : Axis b.N) :
    (shortForce b R ε + G) a =ᶠ[𝓝 X] (shortForce b R δ + G) a := by
  filter_upwards [h.force_eq R a] with Y hy
  simp only [Pi.add_apply,hy]

theorem drag_eq (G : VectorWave b.N) :
    (flowJet b R p ε).drag (shortForce b R ε + G) =ᶠ[𝓝 X]
      (flowJet b R p δ).drag (shortForce b R δ + G) :=
  sum_locally fun a _ ↦ (h.flow_eq he hd a).mul (h.total_eq a)

end Cleared

end CoulombBEC
