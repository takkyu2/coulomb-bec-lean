module

public import CoulombBEC.CoarseDistance

/-!
# Converting the three coordinate distances to physical distances in the box
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

variable {n : ℕ} [NeZero n] {ℓ L R : ℝ}

theorem cell_radius_sq (ℓ : ℝ) (a c : Cell n) :
    siteRadius ℓ (meshSite a - meshSite c)^2 =
      (ℓ/n)^2 * ∑ i, (axisGap (a i) (c i) : ℝ)^2 := by
  rw [radius_sq,div_pow,div_mul_eq_mul_div,mul_div_assoc]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  change ‖ZMod.toAddCircle (a i) - ZMod.toAddCircle (c i)‖^2 = _
  rw [axisGap.physical,div_pow]

theorem lower_cell (hℓ : 0 < ℓ) (hl : L ≤ ℓ/n) (a c : Cell n) (i : Fin 3) :
    L * (axisGap (a i) (c i) : ℝ) ≤ siteRadius ℓ (meshSite a - meshSite c) := by
  refine (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (radius_nn hℓ _)
  rw [mul_pow,cell_radius_sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f:=fun i ↦ (axisGap (a i) (c i) : ℝ)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)) (sq_nonneg _)

theorem cell_apart (hℓ : 0 < ℓ) (hL : 0 ≤ L) (hl : L ≤ ℓ/n)
    {a c : Cell n} (he : a ≠ c) : L ≤ siteRadius ℓ (meshSite a - meshSite c) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact (le_mul_of_one_le_right hL (show (1:ℝ) ≤ axisGap (a i) (c i) by
    exact_mod_cast axisGap.one hi)).trans (lower_cell hℓ hl a c i)

theorem upper_cell (hℓ : 0 < ℓ) (hl : ℓ/n ≤ L) (hr : 0 ≤ R) {a c : Cell n}
    (h : ∀ i, (axisGap (a i) (c i):ℝ) ≤ R) :
    siteRadius ℓ (meshSite a - meshSite c) ≤ 2*L*R := by
  have hp : 0 ≤ ℓ/(n:ℝ) := by positivity
  have hL := hp.trans hl
  apply le_of_sq_le_sq _ (by positivity)
  rw [cell_radius_sq]
  have he := sum_le_sum (s:=univ) (fun i _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (h i) 2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  refine (mul_le_mul (pow_le_pow_left₀ hp hl 2) he (by positivity) (sq_nonneg _)).trans ?_
  norm_num
  nlinarith only [mul_nonneg (sq_nonneg L) (sq_nonneg R)]

theorem radius_chain (hl : 0 < ℓ) (a c d : Site) :
    siteRadius ℓ (a-c) ≤ siteRadius ℓ (a-d) + siteRadius ℓ (d-c) := by
  simpa only [sub_add_sub_cancel] using siteRadius_add hl (a-d) (d-c)

end CoulombBEC
