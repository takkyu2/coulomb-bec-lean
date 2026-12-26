module

public import CoulombBEC.DriftPair
public import CoulombBEC.DriftNoise

/-!
# A second moment bound uniform in the chosen subset of tracks
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {N : ℕ} {A : Type} [Fintype A] [Zero A] [DecidableEq A]
  {M : (Fin N → A) → ℝ} {ζ : A → ℝ}

theorem avg_drift_sq (hm : ∀ x, 0 < M x) (ζ : A → ℝ) (s : Finset (Fin N)) :
    (𝔼 x, M x * (∑ i ∈ s, trackDrift M ζ i x)^2) ≤
      (s.card:ℝ) * ∑ i ∈ s, driftCost M ζ i := by
  unfold driftCost
  rw [← avg_part, mul_expect]
  refine expect_le_expect fun x _ ↦ ?_
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1:ℝ)) (fun i ↦ trackDrift M ζ i x)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  rw [← mul_sum,mul_left_comm (s.card:ℝ)]
  exact mul_le_mul_of_nonneg_left hc (hm x).le

theorem drift_total_sq (hm : ∀ x, 0 < M x) (hz : ∀ a, |ζ a| ≤ 1)
    (s : Finset (Fin N)) :
    (𝔼 x, M x * (∑ i ∈ s, ζ (x i))^2) ≤
      (s.card:ℝ) * (8 * (𝔼 x, M x) + 2 * ∑ i ∈ s, driftCost M ζ i) := by
  have hc (x) : M x * (∑ i ∈ s, ζ (x i))^2 ≤
      2 * (M x * (∑ i ∈ s, driftNoise M ζ i x)^2) +
      2 * (M x * (∑ i ∈ s, trackDrift M ζ i x)^2) := by
    simp only [driftNoise,sum_sub_distrib]
    rw [mul_left_comm 2,mul_left_comm 2,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hm x).le
    nlinarith only [sq_nonneg ((∑ i ∈ s, ζ (x i)) - 2 * ∑ i ∈ s, trackDrift M ζ i x)]
  refine (expect_le_expect (s:=univ) (fun x _ ↦ hc x)).trans ?_
  rw [expect_add_distrib,← mul_expect,← mul_expect]
  linarith only [avg_drift_sq hm ζ s,noise_total hm hz s]

end CoulombBEC
