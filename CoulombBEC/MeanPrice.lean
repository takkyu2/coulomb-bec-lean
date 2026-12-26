module

public import CoulombBEC.AverageUpdate

/-!
# Finite unnormalised exponential comparisons, valid even for zero mass
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Ω : Type} [Fintype Ω] {μ f g : Ω → ℝ} {c d : ℝ}

def MeanBound (μ f : Ω → ℝ) (c : ℝ) :=
  (𝔼 x, μ x * f x) ≤ c * (𝔼 x, μ x)

namespace MeanBound

theorem add (hf : MeanBound μ f c) (hg : MeanBound μ g d) :
    MeanBound μ (fun x ↦ f x + g x) (c+d) := by
  simp only [MeanBound,mul_add,expect_add_distrib,add_mul]
  exact add_le_add hf hg

theorem total {ι : Type} {G : ι → Ω → ℝ} {C : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, MeanBound μ (G i) (C i)) :
    MeanBound μ (fun x ↦ ∑ i ∈ s, G i x) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MeanBound]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun k hk ↦ h _ (mem_insert_of_mem hk))

theorem divide (hf : MeanBound μ f c) (hd : 0 < d) :
    MeanBound μ (fun x ↦ f x / d) (c/d) := by
  unfold MeanBound
  rw [div_eq_mul_inv c,mul_right_comm c]
  simp only [div_eq_mul_inv,← mul_assoc,← expect_mul]
  exact mul_le_mul_of_nonneg_right hf (inv_nonneg.mpr hd.le)

theorem everywhere (hm : ∀ x, 0 ≤ μ x) (hf : ∀ x, μ x ≠ 0 → f x ≤ c) :
    MeanBound μ f c := by
  rw [MeanBound,mul_comm c,expect_mul]
  apply expect_le_expect
  intro x _
  by_cases hx : μ x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (hf _ hx) (hm x)

theorem exp_low (hf : MeanBound μ f c) (hm : ∀ x, 0 ≤ μ x) :
    exp (-c) * (𝔼 x, μ x) ≤ 𝔼 x, μ x * exp (-f x) := by
  have he (x : Ω) : exp (-c) * ((c+1)*μ x - μ x * f x) ≤ μ x * exp (-f x) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c-f x))
      (mul_nonneg (hm x) (exp_pos (-c)).le)
    rw [mul_assoc (μ x) (exp (-c)) (exp (c-f x)),← exp_add,show -c + (c-f x) = -f x by ring] at hh
    exact le_trans (le_of_eq (by ring)) hh
  refine le_trans ?_ (expect_le_expect fun x _ ↦ he x)
  rw [← mul_expect,expect_sub_distrib,← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold MeanBound at hf
  linarith only [hf]

end MeanBound

theorem MeanBound.slice {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    [Nonempty A] {μ f : (I → A) → ℝ} (i : I)
    (hf : ∀ x, MeanBound (fun y ↦ μ (Function.update x i y))
      (fun y ↦ f (Function.update x i y)) c) :
    MeanBound μ f c := by
  rw [MeanBound,avg_update i,avg_update i μ,mul_expect]
  exact expect_le_expect fun x _ ↦ hf x

theorem MeanBound.widen (hf : MeanBound μ f c) (hm : ∀ x, 0 ≤ μ x) (h : c ≤ d) :
    MeanBound μ f d :=
  le_trans hf (mul_le_mul_of_nonneg_right h (Finset.expect_nonneg (fun x _ ↦ hm x)))

end CoulombBEC
