module

public import CoulombBEC.ElementaryPowers

/-!
# An explicit density-uniform regular cost for probes of arbitrary radius
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

variable {d : ℝ}

theorem outer_reduce (d R r t : ℝ) : outerCost d R r t = t^2 * outerCost d R r 1 := by
  have h₁ : linkCharge d (R/r) t = t^2 * linkCharge d (R/r) 1 := by
    unfold linkCharge motionCoeff stressUnit
    ring
  have h₂ : diagCharge d (R/r) t = t^2 * diagCharge d (R/r) 1 := by
    unfold diagCharge motionCoeff stressUnit
    ring
  have h₃ : smoothCharge d (R/r) t = t * smoothCharge d (R/r) 1 := by
    unfold smoothCharge motionCoeff stressUnit
    ring
  rw [outerCost,outerCost,h₁,h₂,h₃]
  ring

theorem field_reduce (hd : 0 < d) (R r P t : ℝ) :
    field d R r P t = t^2 * scaledField d R r P t := by
  have h₁ : shortBudget d (R/r) t = t^2 * reducedShort d (R/r) t := by
    unfold shortBudget shortScale reducedShort stressUnit
    ring
  have h₂ : spinBudget (R/r) P t = t^2 * spinBudget (R/r) P 1 := by
    unfold spinBudget spinScale stressUnit
    ring
  rw [field,fieldExpense,h₁,h₂,reduced_transport hd,reduced_near,outer_reduce,scaledField]
  ring

variable (h : Ground b ψ) (hl : 1 ≤ b.side) (hP : 1 ≤ P) (hd : P^7 ≤ b.density)

include h hl hP hd

theorem kinetic_term (p : Wave) :
    kineticBudget b ψ p ≤ energy b.side p * (b.N * kineticTerm b.density P (energy b.side p)) := by
  have ht := uniform_hessian h hl hP hd
  rw [← div_mul_eq_mul_div] at ht
  have hk := uniform_kinetic h ((one_le_pow₀ hP).trans hd)
  have hu : (b.N : ℝ) * (energy b.side p ^2 * staticConstant / b.density) =
      energy b.side p ^2 * staticConstant * b.volume := by
    have := b.density_pos
    rw [b.number]
    field_simp
  have := energy_nonneg b.side p
  rw [kineticBudget,kineticTerm,mul_add (b.N:ℝ),hu]
  linear_combination 20*(energy b.side p)^2 * ht + 4*(energy b.side p)^3 * hk +
    16*(energy b.side p)^2 * (hessian_bounds h).1

theorem regular_term (R r : ℝ) (p : Wave) :
    resolved b R r p ψ + mismatch b R r p ≤ (b.N * energy b.side p ^ 2) *
      regularTerm b.density R r P (energy b.side p) := by
  have hh := kinetic_term h hl hP hd p
  rw [resolved,mismatch]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hh (energy_nonneg _ _)) le_rfl)
      (by norm_num : (0:ℝ) ≤ 32)) le_rfl).trans_eq ?_
  have := b.density_pos
  rw [regularTerm,ridge,b.number]
  field_simp

theorem total_term (R r κ : ℝ) (p : Wave) :
    loss b R r p ψ κ
      (b.N * field b.density R r P (energy b.side p))
      (b.N * rareCost b.density (R/r) (energy b.side p)) ≤
    (b.N * energy b.side p ^ 2) * totalTerm b.density R r P (energy b.side p) κ := by
  rw [loss,totalTerm,fixedTerm,field_reduce b.density_pos,cost_reduce,← peak_sq]
  linear_combination 4 * regular_term h hl hP hd R r p

end Zoom

end CoulombBEC
