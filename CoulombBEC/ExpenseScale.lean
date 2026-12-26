module

public import CoulombBEC.HitAverages

/-!
# Compatible exponential scales for long-range charges and the sum over records
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Gate

variable {g : Gate} {τ : ℝ} {b : Box}

def slope (g : Gate) (τ : ℝ) :=
  (2*g.costRate*g.tariffRate τ + g.hitRate τ) * g.recordScale

def growth (g : Gate) (τ : ℝ) := g.slope τ + 16*g.leeway^2/g.rate

def prefactor (g : Gate) (τ : ℝ) := 6*exp (2+g.tariffRate τ)

def minimumExpense (g : Gate) (τ : ℝ) :=
  max 1 (max (2*g.costRate)
    (max (2*g.momentRate τ) (8*(g.slope τ + g.tariffRate τ + 22)/g.rate)))

structure Funded (g : Gate) (b : Box) (τ : ℝ) : Prop where
  large : 1 ≤ b.density
  fees : 2*g.costRate ≤ b.density
  fields : 2*g.momentRate τ ≤ b.density
  tail : 8*(g.slope τ + g.tariffRate τ + 22) ≤ g.rate*b.density

theorem funded (h : g.minimumExpense τ ≤ b.density) : g.Funded b τ := by
  simp only [minimumExpense,max_le_iff] at h
  exact ⟨h.1,h.2.1,h.2.2.1,by rw [mul_comm g.rate]; exact (div_le_iff₀ g.rate_pos).mp h.2.2.2⟩

theorem slope_pos (g : Gate) (τ : ℝ) : 0 < g.slope τ := by
  have := g.tariffRate_ge τ
  have := g.costRate_pos
  have := g.recordScale_ge
  have := g.hitRate_pos τ
  unfold slope
  positivity

theorem slope_le (g : Gate) (τ : ℝ) : g.slope τ ≤ g.growth τ :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) g.rate_pos.le)

theorem growth_pos (g : Gate) (τ : ℝ) : 0 < g.growth τ :=
  (g.slope_pos τ).trans_le (g.slope_le τ)

theorem prefactor_ge (g : Gate) (τ : ℝ) : 3 ≤ g.prefactor τ := by
  unfold prefactor
  linarith only [g.tariffRate_ge τ,add_one_le_exp (2+g.tariffRate τ)]

end Gate

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

open Roof

def sizeExpense (τ : ℝ) := g.growth τ / b.density * C.reference

theorem size_pos (τ : ℝ) : 0 < C.sizeExpense τ :=
  mul_pos (div_pos (g.growth_pos τ) b.density_pos) C.reference_pos

theorem slope_le_size (τ : ℝ) :
    g.slope τ / b.density * C.reference ≤ C.sizeExpense τ :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (g.slope_le τ) b.density_pos.le)
    C.reference_pos.le

theorem hazard_le_size (τ : ℝ) :
    2*exp (-(g.rate*b.density/8))*(∑ i, C.risk i) ≤ C.sizeExpense τ := by
  have ht := g.rate_pos
  have hd := b.density_pos
  have hx : exp (-(g.rate*b.density/8)) ≤ 8/(g.rate*b.density) := by
    rw [exp_neg,← one_div]
    have hh := Real.add_one_le_exp (g.rate*b.density/8)
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left C.risk_sum (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ C.reference_pos.le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx zero_le_two)
    (sq_nonneg _)).trans ?_
  rw [Gate.growth,add_div]
  refine le_add_of_nonneg_of_le (div_pos (g.slope_pos τ) hd).le ?_
  exact le_of_eq (by field_simp; ring)

end Corridor

end CoulombBEC
