module

public import CoulombBEC.DipoleReward
public import CoulombBEC.PocketDerivative

/-!
# A joint derivative bound without a factor for the number of probes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] {b : Box} {u : Q → Torus b.N → ℝ} {z : Q → Site}

def jointDir (ℓ : ℝ) {N : ℕ} (g : Q → Torus N → ℝ) (X : Torus N) :=
  ∑ a, (∑ q, |axisD ℓ a (g q) X|)^2

theorem jointDir_nn {N : ℕ} (ℓ : ℝ) (g : Q → Torus N → ℝ) (X : Torus N) :
    0 ≤ jointDir ℓ g X := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem joint_real {N : ℕ} (ℓ : ℝ) (g : Q → Torus N → ℝ) (X : Torus N) :
    ∑ q, realDir ℓ (g q) X ≤ jointDir ℓ g X := by
  unfold realDir jointDir
  rw [sum_comm]
  refine sum_le_sum fun a _ ↦ ?_
  rw [pow_two,mul_sum]
  exact sum_le_sum fun q _ ↦ (sq_abs _).symm.trans_le (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (single_le_sum (f:=fun q ↦ |axisD ℓ a (g q) X|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ q)) (abs_nonneg _))

theorem survey_smooth (hu : ProbeTilt b u) (hl : 1 < b.side/2) (z : Q → Site) :
    BoxSmooth b.side (surveyMass b z u) :=
  BoxSmooth.finSum (s:=univ) fun q _ ↦
    (pocketMass_smooth hl (z q)).mul (hu.smooth q).sq

omit [Fintype Q] in
theorem survey_one_d (hu : ProbeTilt b u) (hl : 1 < b.side/2) (z : Q → Site)
    (q : Q) (a : Axis b.N) (X : Torus b.N) :
    |axisD b.side a (fun Y ↦ pocketMass b (z q) Y * u q Y^2) X| ≤
    2 * |axisD b.side a (sampleBump b.side (1/8) a.1 (z q)) X| +
      2*b.density * |axisD b.side a (u q) X| := by
  rw [(((pocketMass_smooth hl (z q)).varies b.side_pos a X).times
    ((hu.smooth q).varies b.side_pos a X).squares).value]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (hu.small q X))).trans (pocketMass_d hl _ a X)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (pocketMass_nn _ _),abs_of_pos zero_lt_two,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul (pocketMass_le _ _)
    (mul_le_of_le_one_right zero_le_two (hu.small q X)) (by positivity) b.density_pos.le).trans_eq
    (mul_comm _ _)) (abs_nonneg _)

theorem ApartSites.joint_gate (h : ApartSites b.side z) (a : Axis b.N) (X : Torus b.N) :
    (∑ q, |axisD b.side a (sampleBump b.side (1/8) a.1 (z q)) X|)^2 =
      ∑ q, (axisD b.side a (sampleBump b.side (1/8) a.1 (z q)) X)^2 := by
  rw [h.squares b.side_pos (x:=site X a.1)]
  · simp only [sq_abs]
  intro q hq
  rw [off_axis (i:=a.1) (y:=z q) (fun _ hr ↦
    pocket_bump_off (by norm_num) (by norm_num) hr) hq a,abs_zero]

theorem ApartSites.survey_dir (h : ApartSites b.side z) (hu : ProbeTilt b u)
    (hl : 1 < b.side/2) (X : Torus b.N) :
    realDir b.side (surveyMass b z u) X ≤
      16*bumpExpense (1/8) * markFoot b z X + 8*b.density^2 * jointDir b.side u X := by
  let P := fun q (i : Fin b.N) ↦ sampleBump b.side (1/8) i (z q)
  have hb := markFoot_pay (r:=1/8) (by norm_num) (by norm_num) hl z X
  refine le_trans ?_ (add_le_add (show 8 * (∑ q, ∑ i, realDir b.side (P q i) X) ≤
      16*bumpExpense (1/8) * markFoot b z X by unfold P; linarith only [hb]) le_rfl)
  unfold realDir jointDir
  conv_rhs => lhs; rhs; rw [sum_comm]
  simp only [sum_comm (s:=univ) (t:=univ) (f:=fun q (a : Axis b.N) ↦
      axisD b.side a (P q _) X ^2)]
  rw [sum_comm (f:=fun i (a : Axis b.N) ↦ ∑ q, axisD b.side a (P q i) X ^2),
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  let V := fun q Y ↦ pocketMass b (z q) Y * u q Y^2
  have ht := BoxSmooth.d_finSum (V:=V) (s:=univ) (fun q _ ↦
    (pocketMass_smooth hl (z q)).mul (hu.smooth q).sq) b.side_pos a X
  have hd := (abs_sum_le_sum_abs (fun q ↦ axisD b.side a (V q) X) univ).trans
    (sum_le_sum fun q _ ↦ survey_one_d hu hl z q a X)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hd
  rw [show axisD b.side a (surveyMass b z u) X = _ from ht]
  refine (sq_le_sq.mpr (hd.trans (le_abs_self _))).trans ?_
  have h₀ (x y : ℝ) : (2*x + 2*b.density*y)^2 ≤
      8*x^2 + 8*b.density^2*y^2 := by nlinarith only [sq_nonneg (x-b.density*y)]
  refine (h₀ _ _).trans (add_le_add ?_ le_rfl)
  rw [h.joint_gate]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f:=fun i ↦ ∑ q, axisD b.side a (P q i) X ^2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ a.1)) (by norm_num)

end CoulombBEC
