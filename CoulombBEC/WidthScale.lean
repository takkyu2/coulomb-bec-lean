module

public import CoulombBEC.CanonicalWidth

/-!
# Isolating the quadratic energy factor before dividing by the f sum
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε P M τ t d : ℝ}
variable {ψ : Amp b.N} {S : Set (Amp b.N)}

def reducedKinetic (d R P : ℝ) :=
  1536 * (5 * hessianConstant / P^4) / d^2 +
    (2 * (velocityCost R / P^2) + (3 * tailExpense d R + 2 * (hessianConstant / P^4)) / d)

def reducedTransport (d R P : ℝ) :=
  (3 * motionCoeff 1 1 * 1536) * (48 * motionCoeff 1 1 * reducedKinetic d R P)

def reducedShort (d R t : ℝ) :=
  6 * (edgeCost (√t) * stressUnit 1)^2 * shortExpense d R

def reducedField (d R P t : ℝ) :=
  2 * (2 * (reducedShort d R t + 4 * (2 * (spinBudget R P 1 +
    reducedTransport d R P))) + 4 * (2 * (nearExpense d R 1 + farExpense d R 1)))

theorem reduced_transport (hd : 0 < d) (R P t : ℝ) :
    WaveFrame.transportExpense d R P t = t^2 * reducedTransport d R P := by
  have he : WaveFrame.kineticExpense d R P / d^2 = reducedKinetic d R P := by
    rw [WaveFrame.kineticExpense,add_div,mul_div_cancel_left₀ _ (by positivity)]
    rfl
  have hu : motionCoeff d t = motionCoeff 1 1 * t / d := by unfold motionCoeff stressUnit; ring
  rw [WaveFrame.transportExpense,reducedTransport,hu,← he]
  ring

theorem reduced_near (d R t : ℝ) : nearExpense d R t = t^2 * nearExpense d R 1 := by
  unfold nearExpense nearCost incidentScale motionCoeff stressUnit
  ring

theorem reduced_far (d R t : ℝ) : farExpense d R t = t^2 * farExpense d R 1 := by
  have h₁ : linkCharge d R t = t^2 * linkCharge d R 1 := by
    unfold linkCharge motionCoeff stressUnit
    ring
  have h₂ : diagCharge d R t = t^2 * diagCharge d R 1 := by
    unfold diagCharge motionCoeff stressUnit
    ring
  have h₃ : smoothCharge d R t = t * smoothCharge d R 1 := by
    unfold smoothCharge motionCoeff stressUnit
    ring
  rw [farExpense,farExpense,h₁,h₂,h₃]
  ring

theorem reduced_motion (d R t : ℝ) : motionExpense d R t = t^2 * motionExpense d R 1 := by
  unfold motionExpense motionCoeff stressUnit
  ring

theorem reduced_field (hd : 0 < d) (R P t : ℝ) :
    fullExpense d R P t = t^2 * reducedField d R P t := by
  have h₁ : shortBudget d R t = t^2 * reducedShort d R t := by
    unfold shortBudget shortScale reducedShort stressUnit
    ring
  have h₂ : spinBudget R P t = t^2 * spinBudget R P 1 := by
    unfold spinBudget spinScale stressUnit
    ring
  rw [fullExpense,fieldExpense,h₁,h₂,reduced_transport hd,reduced_near,reduced_far,reducedField]
  ring

end CoulombBEC
