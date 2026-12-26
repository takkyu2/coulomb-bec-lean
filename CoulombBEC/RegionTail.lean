module

public import CoulombBEC.RegionFaces
public import CoulombBEC.LocalRecovery

/-!
# Controlling the omitted region with a smoother majorant
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v w : A → ℝ} {S : A → Prop} {U M B : ℝ}

theorem zone_tail (hb : 0 < B) (hm : 2*B ≤ M) (ht : ∀ x, roof S U x ≤ B*w x)
    (hu : ∀ x, u x ≤ roof S U x) (hv : ∀ x, v x ≤ roof S U x)
    (f : Family N A → ℝ) :
    excluded (zone S U M) u f + excluded (zone S U M) v f ≤ 4*B*variation w f := by
  rw [excluded,excluded,← expect_add_distrib,variation,mul_expect]
  refine expect_le_expect fun Y _ ↦ ?_
  by_cases h : zone S U M Y
  · rw [flag_no (not_not.mpr h),zero_mul,zero_mul,add_zero]
    positivity
  rw [flag_yes h,one_mul,one_mul,← add_mul,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hc := crowd_dom Y ht
  have he : 2 < crowd w Y := by
    apply lt_of_mul_lt_mul_left _ hb.le
    rw [mul_comm B]
    exact (hm.trans_lt (lt_of_not_ge h)).trans_le hc
  have ha : crowd u Y ≤ B*crowd w Y := (expect_le_expect fun i _ ↦ hu (Y i)).trans hc
  have hd : crowd v Y ≤ B*crowd w Y := (expect_le_expect fun i _ ↦ hv (Y i)).trans hc
  have hj : 2*crowd w Y ≤ 4*(crowd w Y - 1)^2 := by
    nlinarith [sq_nonneg (crowd w Y - 2)]
  linarith [mul_le_mul_of_nonneg_left hj hb.le]

theorem zone_mean (hw : (𝔼 x,w x) = 1) (ht : ∀ x, roof S U x ≤ B*w x) :
    (𝔼 x,roof S U x) ≤ B := by
  calc
    _ ≤ 𝔼 x,B*w x := expect_le_expect fun x _ ↦ ht x
    _ = B := by rw [← mul_expect,hw,mul_one]

end Turn

end CoulombBEC
