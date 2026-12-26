module

public import CoulombBEC.ExpenseScale

/-!
# Pay for all possible codes before using the exponential tail of the record length
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

open Roof

theorem linear_fee (hd : g.Funded b τ) (hu : ∀ v ∈ U, 0 < v.2) :
    2*(g.costRate/b.density)*C.allowance τ U +
      (g.hitRate τ/b.density)*(C.zone U).card ≤
      1+C.sizeExpense τ + g.slope τ*Roof.weight U := by
  have hb := b.density_pos
  have h₁ : 2*(g.costRate/b.density) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one hb]
    exact hd.fees
  have h₂ : g.slope τ/b.density ≤ g.slope τ :=
    div_le_self (g.slope_pos τ).le hd.large
  have he := mul_le_mul_of_nonneg_left (C.zone_le hu) (div_pos (g.hitRate_pos τ) hb).le
  refine (add_le_add_right he _).trans ?_
  rw [allowance,scale]
  calc
    _ = 2*(g.costRate/b.density) + (g.slope τ/b.density)*C.reference +
        (g.slope τ/b.density)*Roof.weight U := by rw [Gate.slope]; ring
    _ ≤ _ := add_le_add (add_le_add h₁ (C.slope_le_size τ))
      (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))

theorem exponent (hd : g.Funded b τ) (hu : ∀ v ∈ U, 0 < v.2) :
    14*(Roof.weight U:ℝ) + (C.codeExponent τ U + (g.hitRate τ/b.density)*(C.zone U).card) ≤
      2+g.tariffRate τ + C.sizeExpense τ + -(g.rate*b.density/8+3)*(Roof.weight U:ℝ) := by
  have hx := C.linear_fee hd hu
  rw [codeExponent,saving]
  linarith only [hx,mul_le_mul_of_nonneg_right hd.tail
    (Nat.cast_nonneg (α:=ℝ) (Roof.weight U)),Nat.cast_nonneg (α:=ℝ) (Roof.weight U)]

theorem power_cost (hd : g.Funded b τ) (hu : ∀ v ∈ U, 0 < v.2) :
    exp (14*(Roof.weight U:ℝ)) *
      (6*exp (C.codeExponent τ U + (g.hitRate τ/b.density)*(C.zone U).card)) ≤
    g.prefactor τ*exp (C.sizeExpense τ)*exp (-(g.rate*b.density/8+3)*(Roof.weight U:ℝ)) := by
  rw [Gate.prefactor,mul_left_comm _ (6:ℝ),← exp_add,mul_assoc (6:ℝ),← exp_add,
    mul_assoc (6:ℝ),← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (C.exponent hd hu)) (by norm_num)

theorem empty_power (hd : g.Funded b τ) :
    6*exp (C.codeExponent τ ∅ + (g.hitRate τ/b.density)*(C.zone ∅).card) ≤
      g.prefactor τ*exp (C.sizeExpense τ) := by
  simpa [Roof.weight] using C.power_cost (U:=∅) hd (by simp)

theorem empty_rates (τ : ℝ) :
    g.costRate/b.density * (g.tariffRate τ*C.scale ∅) +
      g.hitRate τ/b.density * (C.zone ∅).card ≤ C.sizeExpense τ := by
  have hb := b.density_pos
  have he := mul_le_mul_of_nonneg_left (C.zone_le (U:=∅) (by simp)) (div_pos (g.hitRate_pos τ) hb).le
  refine le_trans (add_le_add_right he _) (le_trans ?_ (C.slope_le_size τ))
  rw [Gate.slope,scale,Roof.weight,sum_empty,Nat.cast_zero,add_zero]
  have ht := g.tariffRate_ge τ
  have hu := g.recordScale_ge
  have hk := g.costRate_pos
  have hx := C.reference_pos
  field_simp
  linarith only [mul_nonneg hk.le (zero_le_one.trans ht)]

end Corridor

end CoulombBEC
