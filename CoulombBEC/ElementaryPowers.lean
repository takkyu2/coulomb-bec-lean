module

public import CoulombBEC.FrequencyPowers
public import CoulombBEC.MovingWidth
public import CoulombBEC.WidthScale

/-!
# Scaling the local collision, stress, and velocity terms
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

/-- Infer the powers by composition and check the final integer inequality. -/
local macro "frequency_bound" : tactic => `(tactic|
  (apply Grows.relax
   · repeat' first
     | exact Grows.const _
     | exact Grows.variable_s
     | exact Grows.variable_v
     | exact Grows.variable_t
     | exact Grows.inv_s
     | exact Grows.inv_v
     | exact Grows.inv_d
     | exact Grows.sqrt_t
     | apply Grows.sub
     | apply Grows.add
     | apply Grows.pow
     | apply Grows.mul
   all_goals decide))

theorem collision_scale (R : ℝ) :
    Grows (fun x ↦ reducedShort x.d (R/(x.s*x.v)) x.t) (-2) 3 := by
  unfold reducedShort edgeCost stressUnit shortExpense ballExpense rimExpense tailExpense
  simp only [div_eq_mul_inv, ← inv_pow, mul_inv_rev, inv_inv]
  frequency_bound

theorem spin_scale (R : ℝ) :
    Grows (fun x ↦ spinBudget (R/(x.s*x.v)) x.s 1) (-2) 0 := by
  unfold spinBudget spinScale stressUnit velocityCost crossedCost
  simp only [div_eq_mul_inv, ← inv_pow, mul_inv_rev]
  frequency_bound

theorem kinetic_scale (R : ℝ) :
    Grows (fun x ↦ reducedTransport x.d (R/(x.s*x.v)) x.s) (-2) 1 := by
  unfold reducedTransport reducedKinetic velocityCost crossedCost tailExpense
  simp only [div_eq_mul_inv, ← inv_pow, mul_inv_rev, inv_inv]
  frequency_bound

theorem near_scale (R : ℝ) :
    Grows (fun x ↦ nearExpense x.d (R/(x.s*x.v)) 1) (-2) 0 := by
  unfold nearExpense nearCost incidentScale motionCoeff stressUnit ballExpense
  simp only [div_eq_mul_inv, mul_inv_rev]
  frequency_bound

theorem outer_scale (R : ℝ) :
    Grows (fun x ↦ outerCost x.d R (x.s*x.v) 1) (-2) 5 := by
  unfold outerCost linkCharge diagCharge price sampleRate smoothCharge motionCoeff stressUnit shieldExpense shieldMass
  simp only [div_eq_mul_inv, ← inv_pow, mul_inv_rev, inv_inv]
  frequency_bound

theorem motion_scale (R : ℝ) :
    Grows (fun x ↦ rareCost x.d (R/(x.s*x.v)) 1) (-2) (-7) := by
  unfold rareCost moving motionCoeff stressUnit ballExpense
  simp only [div_eq_mul_inv, mul_inv_rev]
  frequency_bound

def scaledField (d R r P t : ℝ) :=
  2 * (2 * (reducedShort d (R/r) t + 4 * (2 * (spinBudget (R/r) P 1 +
    reducedTransport d (R/r) P))) + 4 * (2 * (nearExpense d (R/r) 1 + outerCost d R r 1)))

theorem field_scale (R : ℝ) :
    Grows (fun x ↦ scaledField x.d R (x.s*x.v) x.s x.t) (-2) 5 := by
  have h₂ := Grows.const 2
  have h₄ := Grows.const 4
  exact (h₂.mul ((h₂.mul ((collision_scale R).add (h₄.mul (h₂.mul
    ((spin_scale R).add (kinetic_scale R)))))).add (h₄.mul (h₂.mul ((near_scale R).add
      (outer_scale R)))))).relax (by decide) (by decide)

def kineticTerm (d P t : ℝ) :=
  20 * t * (hessianConstant / P^4) + t^2 * staticConstant / d

def regularTerm (d R r P t : ℝ) :=
  32 * (kineticTerm d P t + 4 * smoothSize R * sampleRate r / r^2 / d) +
    (96 * pairCost R * sampleRate r / r^2 / d + 2 * t * ((R/r)^2 * coreError)^2)

def fixedTerm (d R r P t : ℝ) :=
  scaledField d R r P t + regularTerm d R r P t

def totalTerm (d R r P t κ : ℝ) :=
  4 * (fixedTerm d R r P t + (1 + t^2)^2 * (2*κ)^24 * rareCost d (R/r) 1)

theorem regular_scale (R : ℝ) :
    Grows (fun x ↦ regularTerm x.d R (x.s*x.v) x.s x.t) (-2) 5 := by
  unfold regularTerm kineticTerm sampleRate
  simp only [div_eq_mul_inv, ← inv_pow, mul_inv_rev]
  frequency_bound

theorem fixed_scale (R : ℝ) :
    Grows (fun x ↦ fixedTerm x.d R (x.s*x.v) x.s x.t) (-2) 5 :=
  ((field_scale R).add (regular_scale R)).relax (by decide) (by decide)

end Zoom

end CoulombBEC
