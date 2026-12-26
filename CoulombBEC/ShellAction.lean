module

public import CoulombBEC.PairDifferentiation
public import CoulombBEC.TurnField
public import CoulombBEC.CutChange

/-!
# The exact derivative of the centered shell in physical units
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

theorem green_pair (ℓ R ε : ℝ) (i j : Fin N) :
    PairLocal i j (complexifyField (bandGreen ℓ R ε i j)) :=
  fun X Y he ↦ by simp only [complexifyField,bandGreen,sep,he]

theorem bandGreen_swap (ℓ R ε : ℝ) (i j : Fin N) : bandGreen ℓ R ε j i = bandGreen ℓ R ε i j :=
  funext fun X ↦ by simp only [bandGreen,sep_swap ℓ i j X]

theorem axis_pair (ℓ R ε : ℝ) (i j : Fin N) (a : Three) :
    PairLocal i j (forceAxis ℓ R ε i j a) := (green_pair _ _ _ _ _).p _ _

theorem axis_swap (ℓ R ε : ℝ) (hne : i ≠ j) (a : Three) :
    forceAxis ℓ R ε j i a = -forceAxis ℓ R ε i j a :=
  skew_derivative (U := fun i j ↦ complexifyField (bandGreen ℓ R ε i j))
    (green_pair _ _ _ _ _) (congrArg complexifyField (bandGreen_swap _ _ _ _ _)) hne ℓ a

theorem proj_pair (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) :
    PairLocal i j (forceProj ℓ R ε p i j) :=
  PairLocal.sum fun _ _ ↦ (axis_pair _ _ _ _ _ _).scale _

theorem proj_swap (ℓ R ε : ℝ) (p : Wave) (hne : i ≠ j) :
    forceProj ℓ R ε p j i = -forceProj ℓ R ε p i j := by
  simp only [forceProj,axis_swap ℓ R ε hne,smul_neg,sum_neg_distrib]

variable {b : Box}

def shortForce (b : Box) (R ε : ℝ) (a : Axis b.N) :=
  (pairFactor b:ℂ) • ∑ j ∈ univ.erase a.1, forceAxis b.side R ε a.1 j a.2

theorem shell_formula (b : Box) (R ε : ℝ) :
    ∃ z : ℂ, shellPotential b R ε = ((pairFactor b:ℂ)/2) •
      twoBody (fun i j ↦ complexifyField (bandGreen b.side R ε i j)) + (fun _ ↦ z) := by
  let c := (∫ z, siteCore b.side ε z) - ∫ z, siteCore b.side R z
  refine ⟨↑((4*b.density)⁻¹ * ∑ i : Fin b.N, ∑ _ ∈ univ.erase i, c),?_⟩
  funext X
  simp only [shellPotential,pairPotential,twoBody,pairSet_sum,Finset.sum_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,complexifyField,Complex.ofReal_mul,Complex.ofReal_sum,
    mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  unfold c
  simp only [centeredCore,Complex.ofReal_sub]
  simp only [siteCore,radQuot,bandGreen,sep,pairFactor]
  push_cast
  ring

namespace CutBand
variable (h : CutBand b.side R ε)
include h

theorem shell_smooth : BoxSmooth b.side (shellPotential b R ε) := by
  obtain ⟨z,hz⟩ := shell_formula b R ε
  rw [hz]
  exact ((twoBody_smooth (U := fun i j ↦ complexifyField (bandGreen b.side R ε i j))
    (fun i j ↦ (h.smooth i j).cplx)).scale _).add (BoxSmooth.const _ _)

theorem shell_derivative (a : Axis b.N) :
    pD b.side a (shellPotential b R ε) = shortForce b R ε a := by
  obtain ⟨z,hz⟩ := shell_formula b R ε
  have hh (i j : Fin b.N) := (h.smooth i j).cplx
  have ht := twoBody_smooth hh
  rw [hz,(ht.scale _).p_add (BoxSmooth.const _ _) b.side_pos,pD_const,add_zero,
    ht.p_scale b.side_pos,twoBody_derivative b.side_pos hh (green_pair _ _ _)
      (fun i j ↦ congrArg complexifyField (bandGreen_swap _ _ _ i j)),smul_smul,
    div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  rfl

theorem short_smooth (a : Axis b.N) : BoxSmooth b.side (shortForce b R ε a) := by
  rw [← h.shell_derivative]
  exact h.shell_smooth.p _

end CutBand

end CoulombBEC
