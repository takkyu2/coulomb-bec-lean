module

public import CoulombBEC.SignalThird

/-!
# Small increments controlled by the third difference and the oscillation on a larger ball
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {T A M r : ℝ} {F : Space → ℝ}

structure ThirdControl (T A : ℝ) (F : Space → ℝ) : Prop where
  size : 1 ≤ T
  budget : 0 ≤ A
  step : ∀ x y, ‖x‖ ≤ T → ‖y‖ ≤ T → |thirdStep F x y| ≤ A

def oscillates (F : Space → ℝ) (r M : ℝ) :=
  ∀ u, ‖u‖ ≤ r → |F u - F 0| ≤ M

namespace ThirdControl
variable (h : ThirdControl T A F)
include h

theorem doubling (hr : r ≤ T) (hh : oscillates F r M) : oscillates F (2*r) (4*M+A) := by
  intro u hu
  let x := (1/2:ℝ) • u
  have hx : ‖x‖ ≤ r := by
    rw [show ‖x‖ = _ from norm_smul (1/2:ℝ) u,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [hu]
  have he := h.step 0 x ((show ‖(0:Space)‖ = 0 from norm_zero).trans_le (zero_le_one.trans h.size)) (hx.trans hr)
  rw [thirdStep,zero_add,zero_sub,show x+x=u by unfold x; module] at he
  have h₁ := abs_le.mp (hh x hx)
  have h₂ := abs_le.mp (hh (-x) (by rwa [norm_neg]))
  rw [abs_le] at he ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,he.1,he.2]

theorem triple (x y : Space) (hx : ‖x‖ ≤ T) (hy : ‖y‖ ≤ T) :
    3*|F (x+y)-F x| ≤ |F (x-y+(3:ℝ) • y)-F (x-y)| + A := by
  have he := abs_le.mp (h.step x y hx hy)
  rw [show x-y+(3:ℝ) • y = x+y+y by module]
  unfold thirdStep at he
  rcases le_total (F x) (F (x+y)) with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith only [he.1,le_abs_self (F (x+y+y)-F (x-y))]
  rw [abs_of_nonpos (sub_nonpos.mpr ht)]
  linarith only [he.2,neg_le_abs (F (x+y+y)-F (x-y))]

theorem chain (hr : r ≤ T) (hh : oscillates F r M) (n : ℕ) (x y : Space)
    (hx : ‖x‖ + (2*3^n-1)*‖y‖ ≤ r) :
    3^n * |F (x+y)-F x| ≤ 2*M+(3^n-1)*A := by
  induction n generalizing x y with
  | zero =>
    norm_num at hx ⊢
    have h₁ := hh x ((le_add_of_nonneg_right (norm_nonneg _)).trans hx)
    exact (abs_sub_le _ (F 0) _).trans (by
      rw [abs_sub_comm (F 0)]
      linarith only [h₁,hh (x+y) ((norm_add_le ..).trans hx)])
  | succ n ih =>
    have hp : 1 ≤ (3:ℝ)^n := one_le_pow₀ (by norm_num)
    have hz := mul_le_mul_of_nonneg_right hp (norm_nonneg y)
    rw [pow_succ] at hx ⊢
    have hb := h.triple x y (by linarith only [hx,hr,hz,norm_nonneg y])
      (by linarith only [hx,hr,hz,norm_nonneg y,norm_nonneg x])
    have he := ih (x-y) ((3:ℝ) • y) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith only [hx,norm_sub_le x y,norm_nonneg y])
    linarith only [he,mul_le_mul_of_nonneg_left hb (show 0 ≤ (3:ℝ)^n by positivity),
      mul_nonneg (show 0 ≤ (3:ℝ)^n by positivity) h.budget]

end ThirdControl

end CoulombBEC
