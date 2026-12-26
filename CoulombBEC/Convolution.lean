module

public import CoulombBEC.Foldy

/-!
# Volume-uniform Coulomb convolution in three dimensions
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ℓ u : ℝ}

def splitGreen (ℓ u : ℝ) (q : Wave) :=
  if energy ℓ q < u ^ 2 then green ℓ q / u ^ 2 else green ℓ q ^ 2

theorem splitGreen_nonneg (ℓ u : ℝ) (q : Wave) : 0 ≤ splitGreen ℓ u q := by
  have := green_nonneg ℓ q
  unfold splitGreen
  split <;> positivity

theorem splitGreen_bound (hℓ : 0 < ℓ) (hu : 0 < u) (s : Finset Wave) :
    ∑ q ∈ s, splitGreen ℓ u q ≤ 2 * ℓ ^ 3 * shellConstant / u := by
  unfold splitGreen
  rw [sum_ite]
  have ha := coulomb_low hℓ hu (s.filter fun q ↦ energy ℓ q < u ^ 2)
    (fun _ h ↦ (mem_filter.mp h).2)
  have hb := coulomb_high hℓ hu (s.filter fun q ↦ ¬energy ℓ q < u ^ 2)
    (fun _ h ↦ le_of_not_gt (mem_filter.mp h).2)
  simp only [green, one_div, inv_pow] at ha hb ⊢
  rw [← sum_div]
  refine (add_le_add (div_le_div_of_nonneg_right ha (sq_nonneg u)) hb).trans_eq ?_
  field_simp
  ring

theorem split_single {q r : Wave} (hu : 0 < u)
    (hr : u ^ 2 ≤ energy ℓ r) (hh : energy ℓ q ≤ energy ℓ r) :
    green ℓ q * green ℓ r ≤ splitGreen ℓ u q := by
  have hq := green_nonneg ℓ q
  rw [splitGreen]
  split
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sq_pos_of_pos hu) hr) hq
  rename_i h
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le ((sq_pos_of_pos hu).trans_le (le_of_not_gt h)) hh) hq

theorem split_product {p : Wave} (hp : 0 < radius ℓ p) (q : Wave) :
    green ℓ q * green ℓ (p + q) ≤
      splitGreen ℓ (radius ℓ p / 2) q + splitGreen ℓ (radius ℓ p / 2) (p + q) := by
  have he := energy_para ℓ (p + q) q
  rw [add_sub_cancel_right] at he
  have hb : radius ℓ p ^ 2 ≤ 2 * energy ℓ (p + q) + 2 * energy ℓ q :=
    (le_add_of_nonneg_left (energy_nonneg ℓ _)).trans_eq he
  have hu : 0 < radius ℓ p / 2 := by positivity
  rcases le_total (energy ℓ q) (energy ℓ (p+q)) with h | h
  · exact (split_single hu (by linarith) h).trans
      (le_add_of_nonneg_right (splitGreen_nonneg _ _ _))
  rw [mul_comm]
  exact (split_single hu (by linarith) h).trans
    (le_add_of_nonneg_left (splitGreen_nonneg _ _ _))

theorem convolution {p : Wave} (hℓ : 0 < ℓ) (hp : p ≠ 0) (s : Finset Wave) :
    ∑ q ∈ s, green ℓ q * green ℓ (p+q) ≤
      8 * ℓ ^ 3 * shellConstant / radius ℓ p := by
  have hh : 0 < radius ℓ p := by
    have he := energy_pos hℓ hp
    unfold energy at he
    nlinarith [radius_nonneg ℓ p]
  have hu : 0 < radius ℓ p / 2 := by positivity
  refine (sum_le_sum fun q _ ↦ split_product hh q).trans ?_
  rw [sum_add_distrib]
  have ht := splitGreen_bound hℓ hu (s.image fun q ↦ p + q)
  rw [sum_image (fun _ _ _ _ h ↦ add_left_cancel h)] at ht
  refine (add_le_add (splitGreen_bound hℓ hu s) ht).trans_eq ?_
  field_simp
  ring

end CoulombBEC
