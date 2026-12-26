module

public import CoulombBEC.LeadShift
public import CoulombBEC.RawForceBounds
public import CoulombBEC.TurnSupport

/-!
# Cancellation of the two directed compressions in a pair
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {p : Wave} {δ R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def pairDefect (b : Box) (R δ ε : ℝ) (p : Wave) (i j : Fin b.N) (a : Three) (X : Torus b.N) :=
  (pairFactor b:ℂ) * rawTurn b.side R ε p i j a X -
   (compress b.side (closeFlow b δ ε p (i,j)) (i,a) X +
    compress b.side (closeFlow b δ ε p (j,i)) (i,a) X)

def innerCost := rawCost + 11 + 12*freezeCost

def outerCost := rawCost + 12*flowConstant

theorem innerCost_nn : 0 ≤ innerCost := by
  have := rawCost_nn
  have := freezeCost_nn
  unfold innerCost
  positivity

theorem outerCost_nn : 0 ≤ outerCost := by
  have := rawCost_nn
  have := flowConstant_pos
  unfold outerCost
  positivity

namespace SmallBand
variable (h : SmallBand b.side R ε p) (g : SmallBand b.side δ ε p)
include h g

theorem pair_outer (hp : p ≠ 0) (hne : i ≠ j) (hr : 0 < sep b.side i j X)
    (hx : sep b.side i j X ≤ R) (a : Three) :
    ‖pairDefect b R δ ε p i j a X‖ ≤ outerCost * stressScale b p / sep b.side i j X^2 := by
  have hr' : 0 < sep b.side j i X := by rw [sep_swap b.side i j X]; exact hr
  have hb := g.compression_cap hp hne.symm hr' (i,a)
  rw [sep_swap b.side i j X] at hb
  rw [pairDefect]
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pairFactor_pos b).le]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h.raw_cap hr hx a) (pairFactor_pos b).le)
    (add_le_add (g.compression_cap hp hne hr (i,a)) hb)).trans_eq ?_
  unfold outerCost stressScale flowScale
  ring

theorem pair_inner (hx : OpenShell b.side R ε i j X) (hy : OpenShell b.side δ ε i j X)
    (hg : isolation b.side (ε/2) i j X < 1/2) (hg' : isolation b.side (ε/2) j i X < 1/2)
    (a : Three) :
    ‖pairDefect b R δ ε p i j a X‖ ≤
      innerCost * stressScale b p * radius b.side p / sep b.side i j X := by
  have hb := g.compression_lead hy.reverse hg' (i,a)
  rw [sep_swap b.side i j X] at hb
  have he : pairDefect b R δ ε p i j a X =
      ((pairFactor b:ℂ) * (rawTurn b.side R ε p i j a X -
        2*Complex.I*character (kick i p) X*↑(flowLead b.side R ε p i j a X)) +
       Complex.I * (pairFactor b:ℂ) * (character (kick i p) X - character (kick j p) X) *
        ↑(flowLead b.side R ε p i j a X)) -
      ((compress b.side (closeFlow b δ ε p (i,j)) (i,a) X - mainCompression b δ ε p i j (i,a) X) +
       (compress b.side (closeFlow b δ ε p (j,i)) (i,a) X - mainCompression b δ ε p j i (i,a) X)) := by
    simp only [pairDefect,mainCompression,hx.lead_change hy,hy.lead_swap,
      pairSign,hx.ne,ite_true,ite_false]
    push_cast
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (pairFactor_pos b).le,Real.norm_eq_abs]
  have hr := hx.nonzero
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h.raw_cancel hx a) (pairFactor_pos b).le)
    (mul_le_mul (mul_le_mul_of_nonneg_left (phase_gap b.side_pos i j p X) (pairFactor_pos b).le)
      (hx.lead_bound p a) (abs_nonneg _) (mul_nonneg (pairFactor_pos b).le
        (mul_nonneg hr.le (radius_nonneg _ _)))))
    (add_le_add (g.compression_lead hy hg (i,a)) hb)).trans_eq ?_
  unfold innerCost stressScale
  field_simp
  ring

end SmallBand

end CoulombBEC
