module

public import CoulombBEC.PositionWidth
public import CoulombBEC.VelocityRate
public import CoulombBEC.CappedIncidence

/-!
# Integrated controls for kinetic terms in a physical wave frame
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {δ R P : ℝ}

namespace WaveFrame

variable (A : WaveFrame b.side ψ)

def tensorPower (X : Torus b.N) :=
  ∑ j, ∑ i, ‖relativeGrad A.val (A.D j) (A.D i) (A.H j i) X‖^2

def quarticPower (X : Torus b.N) :=
  ∑ j, ‖ratioProd A.val (A.D j) (A.D j) X‖^2

def speedPower (R : ℝ) (X : Torus b.N) :=
  ∑ j : Axis b.N, (incident (ballKernel b.side R 1) j.1 X / b.density)^2 * ‖A.D j X‖^2

def weightedBy (g : Torus b.N → ℝ) (X : Torus b.N) := g X * ‖A.val X‖^2

theorem weighted_budget {g : Torus b.N → ℝ} {C : ℝ}
    (h : IntBudget (positionLaw A.val) g C) : IntBudget volume (A.weightedBy g) C :=
  ⟨(position_int A.base.lp).mp h.1,(positionLaw_integral A.base g).symm.le.trans h.2⟩

theorem tensor_budget (h : Ground b ψ) (hl : 1 ≤ b.side) (hp : 1 ≤ P) (hd : P^7 ≤ b.density) :
    IntBudget volume A.tensorPower (hessianConstant * b.N / P^4) := by
  obtain ⟨hi,he⟩ := h.log_hessian A.base A.first A.second
  have hh := uniform_hessian h hl hp hd
  refine (IntBudget.sum (s := univ) (fun j _ ↦ IntBudget.sum (s := univ) (fun i _ ↦
    (show IntBudget volume (fun X ↦ ‖relativeGrad A.val (A.D j) (A.D i) (A.H j i) X‖^2)
      (normSq (relativeGrad A.val (A.D j) (A.D i) (A.H j i))) from
      ⟨normSq_int (hi j i),le_rfl⟩)))).weaken ?_
  exact he.trans ((le_add_of_nonneg_right (fourth_nonnegative _ _)).trans hh)

theorem quartic_budget (h : Ground b ψ) (hl : 1 ≤ b.side) (hp : 1 ≤ P) (hd : P^7 ≤ b.density) :
    IntBudget volume A.quarticPower (2 * (hessianConstant * b.N / P^4)) := by
  have hi := (h.log_fourth A.base A.first).1
  have he := h.log_diagonal A.base A.first
  exact (IntBudget.sum (s := univ) (fun j _ ↦
    (show IntBudget volume (fun X ↦ ‖ratioProd A.val (A.D j) (A.D j) X‖^2)
      (normSq (ratioProd A.val (A.D j) (A.D j))) from ⟨normSq_int (hi j j),le_rfl⟩))).weaken
    (he.trans (mul_le_mul_of_nonneg_left (uniform_hessian h hl hp hd) zero_le_two))

theorem speed_budget (h : Ground b ψ) (hl : 1 ≤ b.side) (hp : 1 ≤ P) (hd : P^7 ≤ b.density)
    (hr : 0 < R) (hs : R < b.side/2) :
    IntBudget volume (A.speedPower R) (b.N * velocityCost R / P^2) := by
  obtain ⟨hi,he⟩ := h.velocity_incident hl hp hd hr hs A.first
  exact (IntBudget.sum (s := univ) (fun j _ ↦ (show IntBudget volume
    (fun X ↦ (incident (ballKernel b.side R 1) j.1 X / b.density)^2 * ‖A.D j X‖^2)
    (expect (A.D j) fun X ↦ (incident (ballKernel b.side R 1) j.1 X / b.density)^2) from
    ⟨hi j,le_rfl⟩))).weaken he

end WaveFrame

end CoulombBEC
