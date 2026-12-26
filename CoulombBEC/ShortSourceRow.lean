module

public import CoulombBEC.ProjectionPhase

/-!
# Identifying the differentiated scalar in the physical acceleration equation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def shortSlope (b : Box) (R ε : ℝ) (p : Wave) (a : Axis b.N) :=
  pD b.side a (planeScalar b.side p (shortForce b R ε))

namespace CutBand
variable (h : CutBand b.side R ε)
include h

theorem phased_sum (p : Wave) (a : Axis b.N) :
    pD b.side a (twoBody (phasedProj b.side R ε p)) =
      ∑ j ∈ univ.erase a.1, (pD b.side a (phasedProj b.side R ε p a.1 j) +
        pD b.side a (phasedProj b.side R ε p j a.1)) := by
  rw [twoBody,BoxSmooth.p_sum (fun _ _ ↦ h.phased_smooth p _ _) b.side_pos,pairSet_endpoints _ a.1]
  refine add_eq_left.mpr (sum_eq_zero fun e he ↦ ?_)
  split
  · have hk : a.1 ∈ spectators e.1 e.2 := ‹_›
    rw [h.phased_p p (mem_filter.mp he).2,pairSign_zero hk,ite_eq_right (mem_spectators.mp hk).2]
    simp
  rfl

theorem raw_row (p : Wave) (a : Axis b.N) (X : Torus b.N) :
    rawField b.side p (shortForce b R ε) (shortSlope b R ε p) a X =
      (pairFactor b:ℂ) * ∑ j ∈ univ.erase a.1, rawPair b.side R ε p a.1 j a.2 X := by
  rw [rawField,vector_short,shortSlope,plane_short,(twoBody_smooth
    (h.phased_smooth p)).p_scale b.side_pos,h.phased_sum]
  simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hn := (ne_of_mem_erase hj).symm
  have hh := shifted_derivative (proj_pair b.side R ε p) (fun _ _ ↦ proj_swap b.side R ε p) hn b.side a.2
  rw [h.phased_p p hn,h.phased_p p hn.symm,hh]
  simp only [pairSign,ite_true,ite_eq_right hn,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,
    smul_eq_mul,rawPair,phasedProj,Prod.mk.eta]
  push_cast
  ring

end CutBand

end CoulombBEC
