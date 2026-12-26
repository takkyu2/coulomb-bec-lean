module

public import CoulombBEC.WidthError

/-!
# Continuity in the inverse density and inverse momentum cutoff, with radius held fixed
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε P M τ t d : ℝ}
variable {ψ : Amp b.N} {S : Set (Amp b.N)}

theorem reduced_cont (R : ℝ) :
    Continuous (fun x : (ℝ × ℝ) × ℝ ↦ reducedField x.1.2⁻¹ R x.1.1⁻¹ x.2) := by
  simp only [reducedField,reducedShort,shortExpense,ballExpense,rimExpense,tailExpense,
    reducedTransport,reducedKinetic,nearExpense,nearCost,incidentScale,farExpense,
    linkCharge,diagCharge,smoothCharge,samplePrice,shieldExpense,motionCoeff,spinBudget,
    edgeCost,div_eq_mul_inv,inv_pow,inv_inv]
  fun_prop

theorem width_cont (R M τ : ℝ) :
    Continuous (fun x : (ℝ × ℝ) × ℝ ↦ widthError x.1.2⁻¹ R x.1.1⁻¹ M τ x.2) := by
  have hr := reduced_cont R
  have hh : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ (1+x.2^2)⁻¹) :=
    (continuous_const.add (continuous_snd.pow 2)).inv₀ fun x ↦
      (show 0 < 1+x.2^2 by positivity).ne'
  simp only [widthError,radialExpense,motionExpense,motionCoeff,div_eq_mul_inv,inv_pow,inv_inv]
  fun_prop

theorem radius_cont (M τ : ℝ) :
    Continuous (fun x : ℝ × ℝ ↦ widthError 0 x.1 0 M τ x.2) := by
  have hh : Continuous (fun x : ℝ × ℝ ↦ (1+x.2^2)⁻¹) :=
    (continuous_const.add (continuous_snd.pow 2)).inv₀ fun x ↦
      (show 0 < 1+x.2^2 by positivity).ne'
  simp [widthError,radialExpense,motionExpense,reducedField,reducedShort,shortExpense,
    ballExpense,rimExpense,tailExpense,reducedTransport,reducedKinetic,nearExpense,
    nearCost,incidentScale,farExpense,linkCharge,diagCharge,smoothCharge,motionCoeff,
    spinBudget,edgeCost]
  fun_prop

theorem width_corner (M τ t : ℝ) :
    widthError 0 0 0 M τ t = τ*(1+t^2) := by
  simp [widthError,radialExpense,motionExpense,reducedField,reducedShort,shortExpense,
    ballExpense,rimExpense,tailExpense,reducedTransport,reducedKinetic,nearExpense,
    nearCost,incidentScale,farExpense,linkCharge,diagCharge,smoothCharge,motionCoeff,spinBudget]

end CoulombBEC
