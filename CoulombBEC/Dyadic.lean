module

public import CoulombBEC.Convolution

/-!
# A logarithmic shell estimate for the canonical quartic term
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ℓ : ℝ}

theorem dyadic_succ (m : ℕ) : dyadic (m+1) = dyadic m / 2 := by
  rw [dyadic, dyadic, pow_succ]
  ring

theorem envelope_green (ℓ : ℝ) (p : Wave) :
    1 / (energy ℓ p * peak ℓ p) ≤ green ℓ p := by
  rcases (energy_nonneg ℓ p).eq_or_lt with ht|ht
  · simp [green, ← ht]
  apply one_div_le_one_div_of_le ht
  exact le_mul_of_one_le_right ht.le (one_le_plasma _)

theorem shell_weighted (hℓ : 0 < ℓ) (m : ℕ) (s : Finset Wave)
    (hm : ∀ p ∈ s, dyadic (m+1) ^ 2 ≤ energy ℓ p ∧ energy ℓ p < dyadic m ^ 2) :
    ∑ p ∈ s, 1 / (energy ℓ p * peak ℓ p) / radius ℓ p ≤ 2 * (ℓ ^ 3 * shellConstant) := by
  have hlow := coulomb_low hℓ (dyadic_pos m) s fun p hp ↦ (hm p hp).2
  have h1 (p : Wave) (hp : p ∈ s) : 1 / (energy ℓ p * peak ℓ p) / radius ℓ p ≤
      green ℓ p / dyadic (m+1) := by
    have hr := le_of_sq_le_sq (show dyadic (m+1) ^ 2 ≤ radius ℓ p ^ 2 by exact (hm p hp).1)
      (radius_nonneg ℓ p)
    exact (div_le_div_of_nonneg_right (envelope_green ℓ p) (radius_nonneg _ _)).trans
      (div_le_div_of_nonneg_left (green_nonneg _ _) (dyadic_pos _) hr)
  refine (sum_le_sum h1).trans ?_
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right hlow (dyadic_pos (m+1)).le).trans_eq ?_
  rw [dyadic_succ]
  have := dyadic_pos m
  field_simp

theorem logarithmic (hℓ : 0 < ℓ) (m : ℕ) (s : Finset Wave)
    (hm : ∀ p ∈ s, dyadic m ^ 2 ≤ energy ℓ p) :
    ∑ p ∈ s, 1 / (energy ℓ p * peak ℓ p) / radius ℓ p ≤
      (2 * m + 1 : ℝ) * (ℓ ^ 3 * shellConstant) := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    obtain ⟨hs, hh⟩ := lattice_envelope hℓ
    refine (sum_le_sum ?_).trans ((hs.sum_le_tsum s (fun k _ ↦ ?_)).trans hh)
    · intro p hp
      have ht := energy_nonneg ℓ p
      have he := peak_pos ℓ p
      have hr : 1 ≤ radius ℓ p :=
        le_of_sq_le_sq (by simpa only [dyadic, pow_zero, energy] using hm p hp) (radius_nonneg _ _)
      exact div_le_self (by positivity) hr
    · have := energy_nonneg ℓ k
      have := peak_pos ℓ k
      positivity
  | succ m ih =>
    rw [← sum_filter_add_sum_filter_not s (fun k ↦ energy ℓ k < dyadic m ^ 2)]
    have h1 := shell_weighted hℓ m (s.filter (fun k ↦ energy ℓ k < dyadic m ^ 2))
      (fun p h ↦ ⟨hm p (mem_filter.mp h).1, (mem_filter.mp h).2⟩)
    have h2 := ih (s.filter fun k ↦ ¬energy ℓ k < dyadic m ^ 2)
      (fun _ h ↦ le_of_not_gt (mem_filter.mp h).2)
    refine (add_le_add h1 h2).trans_eq ?_
    push_cast
    ring

end CoulombBEC
