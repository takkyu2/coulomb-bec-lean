module

public import CoulombBEC.VelocitySample

/-!
# Squared row bound including the self term of the periodic Hessian
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {ψ : Amp b.N} {F : FieldFn b.N} {u : Wave → ℝ}

theorem shield_power (hr : 0 < R) (hs : R < b.side/8) (X : Torus b.N) :
    ∑ i, shieldSpeed b R X i ^ 2 ≤ 2 * (incidence b (shield b.side R) X +
      b.N * (2/R^4 / b.density)^2) := by
  have he : b.N * (2/R^4 / b.density)^2 =
      ∑ _i : Fin b.N, (2/R^4 / b.density)^2 := by simp
  rw [he,incidence,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [shieldSpeed,← sum_erase_add _ _ (mem_univ i),add_div]
  let u := incident (shield b.side R) i X / b.density
  let w := shield b.side R (relativeSite i i X) / b.density
  have hw : w^2 ≤ (2/R^4 / b.density)^2 := pow_le_pow_left₀
    (div_nonneg (shield_nn _ _ _) b.density_pos.le)
    (div_le_div_of_nonneg_right (shield_cap b.side_pos hr hs _) b.density_pos.le) 2
  change (u+w)^2 ≤ 2 * (u^2 + _)
  nlinarith only [sq_nonneg (u-w),hw]

def shieldExpense (d R : ℝ) :=
  marginalConstant 2 * (2/R^4 * shieldMass R) / d + marginalConstant 3 * (shieldMass R)^2

theorem Ground.law_constant (h : Ground b ψ) (hF : RealWave F ψ) (c : ℝ) :
    IntBudget (positionLaw F) (fun _ ↦ c) c := by
  refine ⟨(position_int hF.lp).mpr ((normSq_int hF.lp).const_mul c),?_⟩
  rw [positionLaw_integral hF,expect,integral_const_mul]
  change c * normSq F ≤ c
  rw [hF.mass_eq,h.2.2.1,mul_one]

theorem Ground.shield_budget (h : Ground b ψ) (hF : RealWave F ψ)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (hr : 0 < R) (hs : R < b.side/8) :
    IntBudget (positionLaw F) (fun X ↦ 2 * (incidence b (shield b.side R) X +
      b.N * (2/R^4 / b.density)^2)) (2 * (b.N * shieldExpense b.density R +
        b.N * (2/R^4 / b.density)^2)) := by
  have hu := h.incidence_upper hl hd hF (shield_nn b.side R) (by positivity : 0 ≤ 2/R^4)
    (shield_cap b.side_pos hr hs) (shield_integral b.side_pos hr hs)
  exact (hu.add (h.law_constant hF _)).scale zero_le_two

end CoulombBEC
