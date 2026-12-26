module

public import CoulombBEC.Current

/-!
# Algebraic current commutators with a pair momentum transfer
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {i j : Fin N}

def shiftCurrent (ℓ : ℝ) (v : Config N) (p : Wave) (f : Amp N) :=
  move v (current ℓ p f) - current ℓ p (move v f)

theorem current_sub (ℓ : ℝ) (p : Wave) (f g : Amp N) :
    current ℓ p (f - g) = current ℓ p f - current ℓ p g := by
  ext x
  simp only [current_apply, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem current_add (ℓ : ℝ) (p : Wave) (f g : Amp N) :
    current ℓ p (f + g) = current ℓ p f + current ℓ p g := by
  ext x
  simp only [current_apply, Pi.add_apply, mul_add, sum_add_distrib]

theorem current_scale (ℓ : ℝ) (p : Wave) (f : Amp N) (t : ℝ) :
    current ℓ p (t • f) = t • current ℓ p f := by
  ext x
  simp only [current_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem shiftCurrent_eval (ℓ : ℝ) (v : Config N) (p : Wave) (f : Amp N) (x : Config N) :
    shiftCurrent ℓ v p f x =
      ∑ k, twiceDot ℓ p (v k) * move (v - kick k p) f x := by
  simp only [shiftCurrent, Pi.sub_apply, move, current_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show x + v - kick k p = x - kick k p + v by abel,
    show x + (v - kick k p) = x - kick k p + v by abel,
    Pi.add_apply, show x k + v k - kick k p k = x k - kick k p k + v k by abel, velocity_add]
  ring

theorem shiftCurrent_two (hij : i ≠ j) (ℓ : ℝ) (v : Config N) (p : Wave) (f : Amp N)
    (hv : ∀ k, k ≠ i → k ≠ j → v k = 0) :
    shiftCurrent ℓ v p f =
      twiceDot ℓ p (v i) • move (v - kick i p) f +
      twiceDot ℓ p (v j) • move (v - kick j p) f := by
  ext x
  rw [shiftCurrent_eval, ← sum_subset (subset_univ ({i, j} : Finset (Fin N)))]
  · simp [hij]
  intro k _ hk
  have hn : k ≠ i ∧ k ≠ j := by simpa using hk
  rw [hv k hn.1 hn.2, twiceDot_zero, zero_mul]

theorem shiftCurrent_pair (hij : i ≠ j) (ℓ : ℝ) (p q : Wave) (f : Amp N) :
    shiftCurrent ℓ (transfer i j q) (-p) f =
      -twiceDot ℓ p q • move (transfer i j q + kick i p) f +
      twiceDot ℓ p q • move (transfer i j q + kick j p) f := by
  rw [shiftCurrent_two hij]
  · simp [hij]
  exact fun k h₁ h₂ ↦ by simp [transfer, h₁, h₂]

theorem transfer_add (i j : Fin N) (p q : Wave) :
    transfer i j (p + q) = transfer i j p + transfer i j q := by
  simp only [transfer, kick_add]
  abel

theorem transfer_sub (i j : Fin N) (p q : Wave) :
    transfer i j (p - q) = transfer i j p - transfer i j q := by
  rw [sub_eq_add_neg, transfer_add, transfer_neg, sub_eq_add_neg]

theorem shiftCurrent_first (hij : i ≠ j) (ℓ : ℝ) (p q : Wave) (f : Amp N) :
    shiftCurrent ℓ (transfer i j q + kick i p) p f =
      (twiceDot ℓ p q + 2 * energy ℓ p) • move (transfer i j q) f +
      -twiceDot ℓ p q • move (transfer i j (q + p)) f := by
  rw [shiftCurrent_two hij]
  · rw [transfer_add, show transfer i j q + kick i p - kick j p =
      transfer i j q + transfer i j p by rw [add_sub_assoc]; rfl]
    simp [hij, Ne.symm hij, twiceDot_add]
  exact fun k h₁ h₂ ↦ by simp [transfer, h₁, h₂]

theorem shiftCurrent_second (hij : i ≠ j) (ℓ : ℝ) (p q : Wave) (f : Amp N) :
    shiftCurrent ℓ (transfer i j q + kick j p) p f =
      twiceDot ℓ p q • move (transfer i j (q - p)) f +
      (-twiceDot ℓ p q + 2 * energy ℓ p) • move (transfer i j q) f := by
  rw [shiftCurrent_two hij]
  · rw [transfer_sub, show transfer i j q + kick j p - kick i p =
      transfer i j q - transfer i j p by unfold transfer; abel]
    simp [hij, twiceDot_add]
  exact fun k h₁ h₂ ↦ by simp [transfer, h₁, h₂]

theorem double_shiftCurrent (hij : i ≠ j) (ℓ : ℝ) (p q : Wave) (f : Amp N) :
    shiftCurrent ℓ (transfer i j q) (-p) (current ℓ p f) -
      current ℓ p (shiftCurrent ℓ (transfer i j q) (-p) f) =
    twiceDot ℓ p q ^ 2 •
      (move (transfer i j (q + p)) f + move (transfer i j (q - p)) f -
        (2 : ℝ) • move (transfer i j q) f) := by
  rw [shiftCurrent_pair hij, shiftCurrent_pair hij, current_add, current_scale, current_scale]
  have h1 := shiftCurrent_first hij ℓ p q f
  have h2 := shiftCurrent_second hij ℓ p q f
  unfold shiftCurrent at h1 h2
  rw [sub_eq_iff_eq_add.mp h1, sub_eq_iff_eq_add.mp h2]
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

end CoulombBEC
