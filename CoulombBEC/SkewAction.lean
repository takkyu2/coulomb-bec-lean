module

public import CoulombBEC.CombinedResidual

/-!
# The skew multiplier has a block for each output label
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def spinMatrix (b : Box) (R ε : ℝ) (p : Wave) (a c : Axis b.N) : FieldFn b.N :=
  if a.1 = c.1 then
    (2*(pairFactor b:ℂ)) • ∑ j ∈ univ.erase a.1, turnField b.side R ε p a.1 j a.2 c.2
  else 0

namespace CutBand
variable (h : CutBand b.side R ε)
include h

theorem spin_smooth (p : Wave) (a c : Axis b.N) :
    BoxSmooth b.side (spinMatrix b R ε p a c) := by
  rw [spinMatrix]
  split
  · exact (BoxSmooth.sum fun _ _ ↦ h.turn_smooth p _ _ _ _).scale _
  exact BoxSmooth.const _ _

omit h in
theorem spin_skew (b : Box) (R ε : ℝ) (p : Wave) (a c : Axis b.N) :
    spinMatrix b R ε p c a = -spinMatrix b R ε p a c := by
  by_cases he : a.1 = c.1
  · simp only [spinMatrix,he,ite_true,turnField_swap b.side R ε p c.1 _ a.2 c.2,
      sum_neg_distrib,smul_neg]
  simp [spinMatrix,he,Ne.symm he]

def circulation (h : CutBand b.side R ε) (p : Wave) :=
  skewField b.side_pos (spinMatrix b R ε p) (h.spin_smooth p) (spin_skew b R ε p)

theorem spin_div (p : Wave) (a : Axis b.N) :
    (h.circulation p).div a =
      (2*(pairFactor b:ℂ)) • ∑ j ∈ univ.erase a.1, turnDiv b.side R ε p a.1 j a.2 := by
  rw [SkewJet.div,Fintype.sum_prod_type,sum_eq_single a.1]
  · simp only [circulation,skewField,spinMatrix,ite_true,turnDiv]
    rw [sum_comm (s:=univ.erase a.1),smul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    have hu (j) (_ : j ∈ univ.erase a.1) := h.turn_smooth p a.1 j a.2 c
    rw [(BoxSmooth.sum hu).p_scale b.side_pos,BoxSmooth.p_sum hu b.side_pos]
  · intro k _ hk
    simp [circulation,skewField,spinMatrix,Ne.symm hk]
  simp

end CutBand

open scoped Classical in
def spinJet (b : Box) (R : ℝ) (p : Wave) (ε : ℝ) : SkewJet b.side b.N :=
  if h : CutBand b.side R ε then h.circulation p
  else skewField b.side_pos (fun _ _ ↦ 0) (fun _ _ ↦ BoxSmooth.const _ _) (by simp)

theorem spinJet_eq (h : CutBand b.side R ε) (p : Wave) :
    spinJet b R p ε = h.circulation p := by
  simp [spinJet,h]

end CoulombBEC
