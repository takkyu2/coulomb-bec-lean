module

public import CoulombBEC.WeightedExponent

/-!
# Tangent-line estimates for the mass of a finite tilted measure
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [Fintype A] {w G : A → ℝ} {C M : ℝ}

theorem exp_mass_lower (hw : ∀ x, 0 ≤ w x) (hg : (𝔼 x, w x * G x) ≤ C * 𝔼 x, w x) :
    exp (-C) * (𝔼 x, w x) ≤ 𝔼 x, w x * exp (-G x) := by
  have hh (x) : exp (-C) * ((1+C)*w x - w x * G x) ≤ w x * exp (-G x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_affine_lower (-G x) (-C)) (hw x))
    exact le_of_eq (by ring)
  have hm := expect_le_expect (s:=univ) (fun x _ ↦ hh x)
  rw [← mul_expect,expect_sub_distrib,← mul_expect] at hm
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hg]) (exp_pos _).le) hm

theorem exp_half_lower (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ C) (hm : M/2 ≤ 𝔼 x, w x)
    (hg : (𝔼 x, w x * G x) ≤ C*M) :
    exp (-(2*C+1)) * M ≤ 𝔼 x, w x * exp (-G x) := by
  have h := hg.trans (show C*M ≤ 2*C*(𝔼 x, w x) by
    linarith only [mul_le_mul_of_nonneg_left hm hc])
  refine le_trans ?_ (exp_mass_lower hw h)
  rw [neg_add,exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  linarith only [hm,mul_le_mul_of_nonneg_left (add_one_le_exp 1)
    (Finset.expect_nonneg (s:=univ) fun x _ ↦ hw x)]

end CoulombBEC
