module

public import CoulombBEC.TimeProbeMoment

/-!
# A finite subprobability estimate for exponential moments
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I : Type} [Fintype I] {b : Box} {τ E C : ℝ}

theorem exp_affine_lower (x t : ℝ) : exp t*(1+(x-t)) ≤ exp x := by
  rw [add_comm (1:ℝ)]
  exact (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

theorem exp_subaverage {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hu : ∑ i, w i ≤ 1) (x : I → ℝ) :
    exp (∑ i, w i * x i) ≤ 1 + ∑ i, w i * exp (x i) := by
  let t := ∑ i, w i * x i
  have h₀ := mul_le_mul_of_nonneg_left (exp_affine_lower 0 t) (sub_nonneg.mpr hu)
  rw [exp_zero,mul_one] at h₀
  have h₁ := sum_le_sum (s:=univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (exp_affine_lower (x i) t) (hw i)
  have ha : ∑ i, w i * (exp t*(1+(x i-t))) = exp t * ((∑ i, w i)*(1-t)+t) := by
    conv_rhs => arg 2; arg 2; unfold t
    rw [sum_mul,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [ha] at h₁
  change exp t ≤ _
  linarith only [h₀,h₁,sum_nonneg (s:=univ) fun i _ ↦ hw i]

theorem PathGrid.Valid.subaverage {j : PathGrid b τ} (h : j.Valid E) (hτ : 0 < τ)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hu : ∑ i, w i ≤ 1) (hc : 0 ≤ C)
    {G : I → j.Path → ℝ} (hb : ∀ i, j.average E (fun y ↦ exp (G i y)) ≤ C) :
    j.average E (fun y ↦ exp (∑ i, w i * G i y)) ≤
      j.average E (fun _ ↦ 1) + C := by
  refine (h.mono hτ (fun y ↦ exp_subaverage hw hu (fun i ↦ G i y))).trans ?_
  rw [j.avg_add]
  apply add_le_add le_rfl
  rw [j.avg_sum]
  simp_rw [j.avg_scale]
  apply le_trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb i) (hw i))
  rw [← sum_mul]
  exact mul_le_of_le_one_left hc hu

end CoulombBEC
