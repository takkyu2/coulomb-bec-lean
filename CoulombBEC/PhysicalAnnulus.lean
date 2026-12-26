module

public import CoulombBEC.ForceLaw
public import CoulombBEC.SkewVelocity
public import CoulombBEC.MotionBudget

/-!
# Explicit moving jets for the density response under the periodic point potential
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {G : VectorWave b.N}

def physicalFamily (b : Box) (R : ℝ) (p : Wave) (G : VectorWave b.N) : TransportFamily b where
  v := flowJet b R p
  T := shortForce b R
  Q ε := shortSlope b R ε p
  F ε := shortForce b R ε + G
  D ε a := pD b.side a (flowJet b R p ε).scalar + (-2:ℂ) •
    pD b.side a ((flowJet b R p ε).drag (shortForce b R ε + G))

theorem SmallBand.flowJet_smooth (h : SmallBand b.side R ε p) (a : Axis b.N) :
    BoxSmooth b.side ((flowJet b R p ε).val a) := by
  rw [flowJet_eq h]
  exact BoxSmooth.sum fun e _ ↦ h.flow_smooth e a

theorem ForceLaw.annular (hg : ForceLaw b R G) (h : SmallBand b.side R ε p) :
    let J := physicalFamily b R p G
    AnnularJet b R ε p (J.v ε) (J.T ε) (J.Q ε) (J.F ε) (J.D ε) := by
  refine ⟨fun a ↦ ?_,fun a ↦ ?_,fun a ↦ ?_,fun a ↦ ?_⟩
  · have hs := h.shell_smooth.jet b.side_pos a
    rw [h.shell_derivative] at hs
    exact hs
  · exact (h.plane_short_smooth p).jet b.side_pos a
  · rw [outer_split]
    have hs := h.shell_smooth.jet b.side_pos a
    rw [h.shell_derivative] at hs
    exact hs.add (hg.valid a)
  exact (flowJet b R p ε).correction_jet b.side_pos h.flowJet_smooth
    (h.force_smooth.add hg.smooth) a

theorem ForceLaw.family (hg : ForceLaw b R G) (h : ShortMode b.side R p) (hp : p ≠ 0) :
    (physicalFamily b R p G).Valid R p :=
  ⟨h.uniform hp,h.eventually.mono fun _ hε ↦ hg.annular hε⟩

theorem SmallBand.raw_residual (h : SmallBand b.side R ε p) (a : Axis b.N) (X : Torus b.N) :
    shortResidual b R p ε a X =
      rawField b.side p (shortForce b R ε) (shortSlope b R ε p) a X -
      (spinJet b R p ε).div a X - pD b.side a (flowJet b R p ε).scalar X := by
  rw [h.short_expression,h.raw_row,spinJet_eq h.toCutBand,h.spin_div,flowJet_eq h]
  simp only [rawTurn,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
  ring

end CoulombBEC
