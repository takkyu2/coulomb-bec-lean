module

public import CoulombBEC.WagerCost

/-!
# Orthogonal increments in the filtration of the revealed labels
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {N : ℕ} {A : Type} [Fintype A] [Zero A] [DecidableEq A]
  {M : (Fin N → A) → ℝ} {ζ : A → ℝ} {i j : Fin N}

def driftNoise (M : (Fin N → A) → ℝ) (ζ : A → ℝ) (i : Fin N) (x : Fin N → A) :=
  ζ (x i) - trackDrift M ζ i x

theorem drift_before (M : (Fin N → A) → ℝ) (ζ : A → ℝ) (h : j < i) (x : Fin N → A) :
    driftNoise M ζ j x = driftNoise M ζ j (preceding i x) := by
  have hm : preceding j (preceding i x) = preceding j x :=
    past_congr fun k hk ↦ preceding_lt (hk.trans h) x
  rw [driftNoise,driftNoise,preceding_lt h,trackDrift,trackDrift,hm]

theorem noise_cross (hm : ∀ x, 0 < M x) (ζ : A → ℝ) (h : j < i) :
    (𝔼 x, M x * (driftNoise M ζ j x * driftNoise M ζ i x)) = 0 := by
  have hh := drift_mean hm ζ i (G:=driftNoise M ζ j) (drift_before M ζ h)
  simp only [driftNoise,mul_sub,expect_sub_distrib] at hh ⊢
  exact sub_eq_zero.mpr hh

theorem noise_diag (hm : ∀ x, 0 < M x) (hz : ∀ a, |ζ a| ≤ 1) (i : Fin N) :
    (𝔼 x, M x * (driftNoise M ζ i x)^2) ≤ 4 * 𝔼 x, M x := by
  rw [mul_expect]
  refine expect_le_expect fun x _ ↦ ?_
  rw [mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ (hm x).le
  rw [← sq_abs]
  have h : |driftNoise M ζ i x| ≤ 2 := (abs_sub _ _).trans
    ((add_le_add (hz _) (trackDrift_bound hm hz i x)).trans (by norm_num))
  nlinarith only [h,abs_nonneg (driftNoise M ζ i x)]

theorem avg_part {B I : Type} [Fintype B] (s : Finset I) (G : I → B → ℝ) :
    (𝔼 x, ∑ j ∈ s, G j x) = ∑ j ∈ s, 𝔼 x, G j x := by
  simp only [expect_eq_sum_div_card,← sum_div]
  rw [sum_comm]

theorem noise_total (hm : ∀ x, 0 < M x) (hz : ∀ a, |ζ a| ≤ 1) (s : Finset (Fin N)) :
    (𝔼 x, M x * (∑ i ∈ s, driftNoise M ζ i x)^2) ≤ (s.card:ℝ) * (4 * 𝔼 x, M x) := by
  let r := driftNoise M ζ
  have hcross (i j : Fin N) (h : j ≠ i) :
      (𝔼 x, M x * (r i x * r j x)) = 0 := by
    rcases h.lt_or_gt with h|h
    · simp_rw [show ∀ x, r i x * r j x = r j x * r i x from fun x ↦ mul_comm _ _]
      exact noise_cross hm ζ h
    · exact noise_cross hm ζ h
  have he (x) : M x * (∑ i ∈ s, r i x)^2 = ∑ i ∈ s, ∑ j ∈ s, M x * (r i x * r j x) := by
    rw [sq,sum_mul,mul_sum]
    simp_rw [mul_sum]
  change (𝔼 x, M x * (∑ i ∈ s, r i x)^2) ≤ _
  simp_rw [he,avg_part]
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  rw [sum_eq_single_of_mem i hi (fun j _ h ↦ hcross i j h)]
  simp only [← sq]
  exact noise_diag hm hz i

end CoulombBEC
