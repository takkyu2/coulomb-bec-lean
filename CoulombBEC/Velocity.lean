module

public import CoulombBEC.Translation

/-!
# The current as a finite kinetic-energy difference
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ}

@[simp] theorem twiceDot_zero (ℓ : ℝ) (p : Wave) : twiceDot ℓ p 0 = 0 := by simp [twiceDot]

@[simp] theorem twiceDot_neg (ℓ : ℝ) (p q : Wave) :
    twiceDot ℓ p (-q) = -twiceDot ℓ p q := by
  simp [twiceDot, mul_neg, neg_mul, sum_neg_distrib]

theorem twiceDot_symm (ℓ : ℝ) (p q : Wave) : twiceDot ℓ p q = twiceDot ℓ q p := by
  unfold twiceDot
  congr 1
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp] theorem twiceDot_neg_left (ℓ : ℝ) (p q : Wave) :
    twiceDot ℓ (-p) q = -twiceDot ℓ p q := by rw [twiceDot_symm, twiceDot_neg, twiceDot_symm]

@[simp] theorem twiceDot_self (ℓ : ℝ) (p : Wave) :
    twiceDot ℓ p p = 2 * energy ℓ p := by simp only [twiceDot, energy_components, sq]

theorem twiceDot_add (ℓ : ℝ) (p q r : Wave) :
    twiceDot ℓ p (q + r) = twiceDot ℓ p q + twiceDot ℓ p r := by
  simp only [twiceDot, Pi.add_apply, Int.cast_add, add_mul, mul_add, sum_add_distrib]

theorem twiceDot_sub (ℓ : ℝ) (p q r : Wave) :
    twiceDot ℓ p (q - r) = twiceDot ℓ p q - twiceDot ℓ p r := by
  rw [sub_eq_add_neg, twiceDot_add, twiceDot_neg, sub_eq_add_neg]

theorem twiceDot_bound (ℓ : ℝ) (p q : Wave) :
    twiceDot ℓ p q ^ 2 ≤ 4 * (energy ℓ p * energy ℓ q) := by
  rw [twiceDot, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, energy_components, energy_components]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (by norm_num)

theorem energy_shift (ℓ : ℝ) (p q : Wave) :
    energy ℓ (q + p) = energy ℓ q + velocity ℓ p q := by
  simp only [velocity, energy_components, twiceDot, mul_sum, ← sum_add_distrib, Pi.add_apply,
    Int.cast_add]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem velocity_add (ℓ : ℝ) (p q r : Wave) :
    velocity ℓ p (q + r) = velocity ℓ p q + twiceDot ℓ p r := by
  simp only [velocity, twiceDot_add, add_assoc]

theorem velocity_flip (ℓ : ℝ) (p q : Wave) :
    velocity ℓ (-p) (q + p) = -velocity ℓ p q := by
  simp only [velocity, twiceDot_neg_left, twiceDot_add, twiceDot_self, energy_neg]
  ring

theorem velocity_out (ℓ : ℝ) (p q : Wave) :
    velocity ℓ p (q - p) = -velocity ℓ (-p) q := by
  simp only [velocity, twiceDot_sub, twiceDot_neg_left, twiceDot_self, energy_neg]
  ring

theorem velocity_cube (ℓ : ℝ) (p q : Wave) :
    velocity ℓ p q ^ 3 + velocity ℓ (-p) q ^ 3 =
    2 * energy ℓ p ^ 3 + 6 * energy ℓ p * twiceDot ℓ p q ^ 2 := by
  simp only [velocity, energy_neg, twiceDot_neg_left]
  ring

theorem velocity_sq (ℓ : ℝ) (p : Wave) (x : Config N) (i : Fin N) :
    velocity ℓ p (x i) ^ 2 ≤
      (2 * energy ℓ p ^ 2 + 8 * energy ℓ p) * (1 + free ℓ x) := by
  have h := twiceDot_bound ℓ p (x i)
  have h1 := mul_le_mul_of_nonneg_left (energy_le_free ℓ x i) (energy_nonneg ℓ p)
  unfold velocity
  linarith [sq_sum_bound (energy ℓ p) (twiceDot ℓ p (x i)), energy_nonneg ℓ p,
    mul_nonneg (sq_nonneg (energy ℓ p)) (free_nonneg ℓ x)]

theorem free_kick (ℓ : ℝ) (x : Config N) (i : Fin N) (p : Wave) :
    free ℓ (x + kick i p) = free ℓ x + velocity ℓ p (x i) := by
  rw [← sub_eq_iff_eq_add', free, free, ← sum_sub_distrib, sum_eq_single i]
  · rw [Pi.add_apply, kick_same, energy_shift, add_sub_cancel_left]
  · intro j _ hji
    simp [hji]
  simp

theorem current_apply (ℓ : ℝ) (p : Wave) (f : Amp N) (x : Config N) :
    current ℓ p f x = ∑ i, velocity ℓ p ((x - kick i p) i) * f (x - kick i p) := by
  rw [current, Finset.sum_apply]
  rfl

theorem Boson.current {f : Amp N} (hf : Boson f) (ℓ : ℝ) (p : Wave) :
    Boson (current ℓ p f) := by
  intro σ x
  rw [current_apply, current_apply, ← Equiv.sum_comp σ
    (fun i ↦ velocity ℓ p ((x - kick i p) i) * f (x - kick i p))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← kick_comp σ i p, ← hf σ (x - kick (σ i) p)]
  rfl

end CoulombBEC
