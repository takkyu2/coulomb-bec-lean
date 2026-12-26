module

public import CoulombBEC.MeanBracket

/-!
# Two-sided multiplicative estimates including vanishing factors
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {a b c d r s : ℝ}

structure RatioBand (a b r : ℝ) : Prop where
  nn : 0 ≤ b
  lower : exp (-r) * b ≤ a
  upper : a ≤ exp r * b

namespace RatioBand

theorem left (h : RatioBand a b r) : 0 ≤ a :=
  (mul_nonneg (exp_pos _).le h.nn).trans h.lower

theorem refl (ha : 0 ≤ a) : RatioBand a a 0 := by
  exact ⟨ha,by simp,by simp⟩

theorem le (h : RatioBand a b r) (hr : r ≤ s) : RatioBand a b s :=
  ⟨h.nn,le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hr)) h.nn) h.lower,
    h.upper.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hr) h.nn)⟩

theorem symm (h : RatioBand a b r) : RatioBand b a r := by
  refine ⟨h.left,?_,?_⟩
  · simpa only [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] using
      mul_le_mul_of_nonneg_left h.upper (exp_pos (-r)).le
  simpa only [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] using
    mul_le_mul_of_nonneg_left h.lower (exp_pos r).le

theorem trans (h : RatioBand a b r) (g : RatioBand b c s) : RatioBand a c (r+s) := by
  refine ⟨g.nn,?_,?_⟩
  · rw [show -(r+s) = -r + -s by ring,exp_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left g.lower (exp_pos _).le).trans h.lower
  rw [exp_add,mul_assoc]
  exact h.upper.trans (mul_le_mul_of_nonneg_left g.upper (exp_pos _).le)

theorem mul (h : RatioBand a b r) (g : RatioBand c d s) :
    RatioBand (a*c) (b*d) (r+s) := by
  refine ⟨mul_nonneg h.nn g.nn,?_,?_⟩
  · rw [show -(r+s) = -r + -s by ring,exp_add,mul_mul_mul_comm]
    exact mul_le_mul h.lower g.lower (mul_nonneg (exp_pos _).le g.nn) h.left
  rw [exp_add,mul_mul_mul_comm (exp r)]
  exact mul_le_mul h.upper g.upper g.left (mul_nonneg (exp_pos _).le h.nn)

theorem inv (h : RatioBand a b r) : RatioBand a⁻¹ b⁻¹ r := by
  rcases h.nn.eq_or_lt with he|he
  · subst b
    have ha := h.upper.antisymm' (by simpa using h.left)
    simp only [mul_zero] at ha
    subst a
    exact ⟨by simp,by simp,by simp⟩
  have ha := lt_of_lt_of_le (mul_pos (exp_pos _) he) h.lower
  refine ⟨(inv_pos.mpr he).le,?_,?_⟩
  · rw [exp_neg,← mul_inv]
    exact inv_anti₀ ha h.upper
  rw [← neg_neg r,exp_neg,← mul_inv]
  exact inv_anti₀ (mul_pos (exp_pos _) he) h.lower

theorem div (h : RatioBand a b r) (g : RatioBand c d s) :
    RatioBand (a/c) (b/d) (r+s) := by simpa only [div_eq_mul_inv] using h.mul g.inv

theorem avg {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, RatioBand (f x) (g x) r) :
    RatioBand (𝔼 x, f x) (𝔼 x, g x) r := by
  refine ⟨Finset.expect_nonneg fun x _ ↦ (h x).nn,?_,?_⟩
  · rw [mul_expect]
    exact expect_le_expect fun x _ ↦ (h x).lower
  rw [mul_expect]
  exact expect_le_expect fun x _ ↦ (h x).upper

end RatioBand

end CoulombBEC
