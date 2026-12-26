module

public import CoulombBEC.Operator

/-!
# Absolute summability of distinct-pair Fourier correlations in H²
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {i j : Fin N}

def budget (ℓ : ℝ) (f : Amp N) (i : Fin N) (q : Wave) (x : Config N) :=
  level ℓ 1 x ^ 2 * f x ^ 2 * weight ℓ (x i + q) ^ 2

theorem Regular.budget (h : Regular ℓ f) (i : Fin N) (q : Wave) :
    Summable (CoulombBEC.budget ℓ f i q) := by
  apply (h.level_sum le_rfl).of_nonneg_of_le (fun x ↦ by unfold CoulombBEC.budget; positivity)
  intro x
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (weight_pos ℓ _).le (weight_le _ _))

theorem Regular.budget_row (h : Regular ℓ f) (hℓ : 0 < ℓ) (i : Fin N)
    {σ : Wave → Wave} (hi : Function.Injective σ) (s : Finset Wave) :
    ∑ q ∈ s, ∑' x, CoulombBEC.budget ℓ f i (σ q) x ≤
    (1 + ℓ ^ 3 * shellConstant) * ∑' x, level ℓ 1 x ^ 2 * f x ^ 2 := by
  have hs := fun q (_ : q ∈ s) ↦ h.budget i (σ q)
  rw [← Summable.tsum_finsetSum hs, ← tsum_mul_left]
  refine (summable_sum hs).tsum_le_tsum ?_ (Summable.mul_left _ h)
  intro x
  have hinj : Function.Injective (fun q ↦ x i + σ q) :=
    fun _ _ he ↦ hi (add_left_cancel he)
  have he := weight_sq_sum hℓ (s.image (fun q ↦ x i + σ q))
  rw [sum_image hinj.injOn] at he
  unfold CoulombBEC.budget
  rw [← mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)

private theorem weighted_twice (a b X Y : ℝ) (hx : 0 < X) (hy : 0 < Y) :
    2 * |a * b| ≤ X ^ 2 * a ^ 2 * (1 / Y) ^ 2 + Y ^ 2 * b ^ 2 * (1 / X) ^ 2 := by
  have h := abs_product_bound (X * a * (1 / Y)) (Y * b * (1 / X))
  rw [show X * a * (1 / Y) * (Y * b * (1 / X)) = a * b by field_simp] at h
  simpa only [mul_pow] using h

theorem budget_point (hij : i ≠ j) (ℓ : ℝ) (f g : Amp N) (q : Wave) (x : Config N) :
    2 * |f x * g (x + transfer i j q)| ≤
      budget ℓ f i q x + budget ℓ g i (-q) (x + transfer i j q) := by
  let y := x + transfer i j q
  have he : y i = x i + q := by simp [y, hij]
  have aux (v : Config N) : (1 + energy ℓ (v i)) ^ 2 ≤ level ℓ 1 v ^ 2 :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (energy_nonneg _ _))
      (add_le_add le_rfl (energy_le_free ℓ v i)) 2
  have hh := weighted_twice (f x) (g y) (1 + energy ℓ (x i)) (1 + energy ℓ (y i))
    (add_pos_of_pos_of_nonneg one_pos (energy_nonneg _ _))
    (add_pos_of_pos_of_nonneg one_pos (energy_nonneg _ _))
  refine hh.trans ?_
  change _ ≤ budget ℓ f i q x + budget ℓ g i (-q) y
  unfold budget weight
  rw [show y i + -q = x i by rw [he, add_neg_cancel_right], ← he]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (aux x) (sq_nonneg _)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (aux y) (sq_nonneg _)) (sq_nonneg _))

theorem Regular.corr_summable (hf : Regular ℓ f) (hg : Regular ℓ g) (hℓ : 0 < ℓ)
    (hij : i ≠ j) : Summable (fun q ↦ corr f g (transfer i j q)) := by
  have hr (q : Wave) : 2 * |corr f g (transfer i j q)| ≤
      (∑' x, CoulombBEC.budget ℓ f i q x) +
      ∑' x, CoulombBEC.budget ℓ g i (-q) x := by
    have ht := hf.budget i q
    have ht' := shift_series (hg.budget i (-q)) (transfer i j q)
    have hs := hf.domain.corr_sum hg.domain (transfer i j q)
    have h := (hs.abs.mul_left 2).tsum_le_tsum (budget_point hij ℓ f g q) (ht.add ht')
    rw [tsum_mul_left, ht.tsum_add ht', tsum_shift (CoulombBEC.budget ℓ g i (-q))] at h
    exact (mul_le_mul_of_nonneg_left (abs_tsum hs) (by norm_num)).trans h
  let c (u : Amp N) := (1 + ℓ ^ 3 * shellConstant) * ∑' x, level ℓ 1 x ^ 2 * u x ^ 2
  apply Summable.of_abs
  refine summable_of_sum_le (c := (c f + c g) / 2) (fun _ ↦ abs_nonneg _) fun s ↦ ?_
  rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2), mul_sum]
  refine le_trans (sum_le_sum (fun q _ ↦ hr q)) ?_
  rw [sum_add_distrib]
  exact add_le_add (hf.budget_row hℓ i Function.injective_id s)
    (hg.budget_row hℓ i (σ := fun q ↦ -q) neg_injective s)

theorem Regular.pairs_sum (hf : Regular ℓ f) (hg : Regular ℓ g) (hℓ : 0 < ℓ) :
    Summable (pairs f g) := by
  unfold pairs
  refine summable_sum fun i _ ↦ summable_sum fun j _ ↦ ?_
  by_cases h : i = j
  · simp [h]
  simpa only [ite_eq_right h] using hf.corr_summable hg hℓ h

end CoulombBEC
