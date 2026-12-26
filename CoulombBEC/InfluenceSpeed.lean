module

public import CoulombBEC.GradientBudget
public import CoulombBEC.InfluenceSquare

/-!
# Combining isolation, the Hardy estimate, and a fourth moment without a density floor
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

theorem incident_one_sq {N : ℕ} (ℓ R : ℝ) (k : Fin N) (X : Torus N) :
    incident (ballKernel ℓ R 0) k X ≤ incident (ballKernel ℓ R 1) k X ^ 2 := by
  rw [sq,incident,incident,sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  rw [← ballKernel_sq,sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun j ↦ ballKernel ℓ R 1 (relativeSite k j X)) (fun _ _ ↦ ballKernel_nn _ _ _ _) hj)
    (ballKernel_nn _ _ _ _)

theorem sum_label3 {N : ℕ} (u : Fin N → ℝ) : ∑ a : Axis N, u a.1 = 3 * ∑ j, u j := by
  rw [Fintype.sum_prod_type]
  simp [← mul_sum]

variable {b : Box} {ψ : Amp b.N} {δ R P : ℝ}

namespace WaveFrame

variable (A : WaveFrame b.side ψ)

def speedMajorant (R : ℝ) (X : Torus b.N) :=
  2 * A.speedPower R X + (3 * A.weightedBy (incidence b (tailSlice b.side R)) X +
    A.quarticPower X) / b.density

theorem speed_majorant_budget (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hp : 1 ≤ P) (hd : P^7 ≤ b.density) (hr : 0 < R) (hs : R < b.side/4) :
    IntBudget volume (A.speedMajorant R)
      (2 * (b.N * velocityCost R / P^2) + (3 * (b.N * tailExpense b.density R) +
        2 * (hessianConstant * b.N / P^4)) / b.density) := by
  have h1 := (one_le_pow₀ hp).trans hd
  exact ((A.speed_budget h hl hp hd hr (by linarith)).scale zero_le_two).add
    ((((A.weighted_budget (h.tail_incidence hl h1 A.base hr hs)).scale
      (show (0:ℝ) ≤ 3 by norm_num)).add
        (A.quartic_budget h hl hp hd)).divide b.density_pos.le)

theorem speed_control {s : Finset (Fin b.N × Fin b.N)} {σ : ℝ} {X : Torus b.N}
    (hz : A.val X ≠ 0) (hs : FamilyAt b.side σ δ X s) (hd : δ ≤ R) :
    ∑ j : Axis b.N, ((∑ e ∈ s, influence b.side X e j.1 / sep b.side e.1 e.2 X ^ 2) /
       b.density^2 * ‖A.D j X‖^2) ≤ A.speedMajorant R X := by
  have hp := b.density_pos
  let t (k : Fin b.N) := incident (tailSlice b.side R) k X / b.density
  have ht (k) : 0 ≤ t k := div_nonneg (sum_nonneg fun _ _ ↦ tailSlice_nn _ _ _) hp.le
  have he (j : Axis b.N) :
      ((∑ e ∈ s, influence b.side X e j.1 / sep b.side e.1 e.2 X ^ 2) /
       b.density^2 * ‖A.D j X‖^2) ≤
      2 * ((incident (ballKernel b.side R 1) j.1 X / b.density)^2 * ‖A.D j X‖^2) +
        (t j.1 ^ 2 * ‖A.val X‖^2 + ‖ratioProd A.val (A.D j) (A.D j) X‖^2) / b.density := by
    have hh := hs.column_speed j.1 hd
    rw [← tailSlice_incident] at hh
    have hu := hh.trans (add_le_add
      (mul_le_mul_of_nonneg_left (incident_one_sq _ _ _ _) zero_le_two) le_rfl)
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu (sq_nonneg _))
      (sq_nonneg _)).trans ?_
    have hy := log_young zero_lt_one hz (A.D j X) (t j.1)
    rw [one_pow,div_one,one_mul] at hy
    have hn := mul_nonneg (ht j.1) (sq_nonneg ‖A.D j X‖)
    rw [add_div,add_mul,mul_div_assoc,mul_assoc,← div_pow]
    apply add_le_add le_rfl
    rw [show incident (tailSlice b.side R) j.1 X / b.density^2 * ‖A.D j X‖^2 =
      t j.1 * ‖A.D j X‖^2 / b.density by unfold t; ring]
    exact div_le_div_of_nonneg_right (by unfold ratioProd; linarith) hp.le
  refine (sum_le_sum fun j _ ↦ he j).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← sum_div,sum_add_distrib,← sum_mul,
    sum_label3 (fun k ↦ t k^2),speedMajorant,weightedBy,incidence,mul_assoc]
  rfl

end WaveFrame

end CoulombBEC
