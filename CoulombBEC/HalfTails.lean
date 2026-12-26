module

public import CoulombBEC.MixedStep
public import CoulombBEC.CensusBounds

/-!
# Half-integer weights for simultaneous measurements in a two-dimensional array
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ℓ r s : ℝ}

def halfTail (m : ℕ) (r : ℝ) := 1 / ((1+r)^m * Real.sqrt (1+r))

theorem halfTail_pos (m : ℕ) (hr : 0 ≤ r) : 0 < halfTail m r := by
  unfold halfTail; positivity

theorem halfTail_cont (m : ℕ) (hl : 0 < ℓ) : Continuous (fun x ↦ halfTail m (siteRadius ℓ x)) :=
  continuous_const.div (((continuous_const.add (siteRadius_cont ℓ)).pow m).mul
    (continuous_const.add (siteRadius_cont ℓ)).sqrt) fun x ↦
      (mul_pos (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (radius_nn hl x)) m)
        (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (radius_nn hl x)))).ne'

theorem halfTail_lower {m : ℕ} (hr : 0 ≤ r) :
    halfTail (m+1) r ≤ halfTail m r := by
  have hs : 1 ≤ 1+r := le_add_of_nonneg_right hr
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (Nat.le_succ _)) (by positivity))

theorem cubeTail_le (hr : 0 ≤ r) : cubeTail r ≤ halfTail 2 r := by
  have he : Real.sqrt (1+r) ≤ 1+r := by
    nlinarith only [hr,sq_nonneg r,Real.sq_sqrt (by linarith : 0 ≤ 1+r)]
  exact one_div_le_one_div_of_le (by positivity)
    ((mul_le_mul_of_nonneg_left he (sq_nonneg (1+r))).trans_eq (by ring))

theorem cubeTail_factor (hr : 0 ≤ r) :
    cubeTail r = Real.sqrt (halfTail 2 r) * Real.sqrt (halfTail 3 r) := by
  apply (sq_eq_sq₀ (cubeTail_pos hr).le (mul_nonneg
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (halfTail_pos _ hr).le,Real.sq_sqrt (halfTail_pos _ hr).le]
  rw [halfTail,halfTail,div_mul_div_comm,mul_mul_mul_comm,← sq (Real.sqrt _),
    Real.sq_sqrt (by linarith),cubeTail,div_pow]
  congr 1 <;> ring

theorem halfTail_near (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : s ≤ r + 1) :
    halfTail 3 r ≤ 16 * halfTail 3 s := by
  have ht : 1+s ≤ 2*(1+r) := by linarith
  have hl : Real.sqrt (1+s) ≤ 2 * Real.sqrt (1+r) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
    linarith
  unfold halfTail
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul (pow_le_pow_left₀ (by positivity) ht 3) hl
    (by positivity) (by positivity)]

theorem halfTail_covers (hl : 0 < ℓ) (x : Site) :
    reached ℓ 4 x ≤ 625 * halfTail 3 (siteRadius ℓ x) := by
  have hn := radius_nn hl x
  unfold reached
  split
  next hx =>
    unfold halfTail
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have h₁ : (1+siteRadius ℓ x)^3 ≤ 5^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h₂ : Real.sqrt (1+siteRadius ℓ x) ≤ 5 := by
      apply Real.sqrt_le_iff.mpr; constructor <;> linarith
    linarith only [mul_le_mul h₁ h₂ (by positivity) (by norm_num)]
  exact mul_nonneg (by norm_num) (halfTail_pos _ hn).le

end CoulombBEC
