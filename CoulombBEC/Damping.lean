module

public import CoulombBEC.Observable

/-!
# A polynomial truncation with bounded derivative and no singular division
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {U : FieldFn N} {dU : Axis N → FieldFn N}

theorem Observable.pow (h : Observable ℓ U dU) (n : ℕ) :
    Observable ℓ (fun X ↦ U X ^ n)
      (fun a X ↦ (n:ℂ) * U X ^ (n-1) * dU a X) := by
  induction n with
  | zero => simpa using Observable.constant (N := N) ℓ 1
  | succ n ih =>
    apply (ih.mul h).congr
    · exact fun X ↦ (pow_succ ..).symm
    intro a X
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
      ring

theorem damping_power {s : ℝ} (h : 0 ≤ s) (hs : s ≤ 1) (n : ℕ) :
    (n:ℝ) * (1-s) * s^n ≤ 1-s^n ∧
    1-s^n ≤ (n:ℝ) * (1-s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := pow_le_one₀ h hs (n := n)
    rw [Nat.cast_succ,pow_succ]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right ih.1 h, mul_le_of_le_one_right
        (sub_nonneg.mpr hs) ((pow_succ s n).symm.trans_le (pow_le_one₀ h hs))]
    · nlinarith only [ih.2,mul_le_of_le_one_right (sub_nonneg.mpr hs) h₁]

theorem damping_step {s : ℝ} (h : 0 ≤ s) (hs : s ≤ 1) (n : ℕ) :
    ((n+1:ℕ):ℝ) * (1-s) * s^n ≤ 1-s^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ s (n+1)]
    have hh := mul_le_mul_of_nonneg_left (show s^(n+1) ≤ s^n from
      pow_le_pow_of_le_one h hs (Nat.le_succ n))
      (mul_nonneg (show 0 ≤ ((n+1:ℕ):ℝ) by positivity) (sub_nonneg.mpr hs))
    linear_combination ih + hh

theorem damping_bounds (n : ℕ) {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ ((n+1:ℕ):ℝ)) :
    let s := 1 - y / ((n+1:ℕ):ℝ)
    let z := 1 - s^(n+1)
    0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧ z ≤ y ∧ y ≤ (1+y)*z ∧ y*s^n ≤ z := by
  intro s z
  have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hs : 0 ≤ s := sub_nonneg.mpr ((div_le_one hn).mpr hu)
  have hs' : s ≤ 1 := sub_le_self _ (div_nonneg hy hn.le)
  have he : ((n+1:ℕ):ℝ)*(1-s) = y := by
    rw [show 1-s = y/((n+1:ℕ):ℝ) by unfold s; ring,mul_div_cancel₀ _ hn.ne']
  have hh := damping_power hs hs' (n+1)
  have ha := damping_step hs hs' n
  rw [he] at hh ha
  refine ⟨hs, hs', sub_nonneg.mpr (pow_le_one₀ hs hs'), sub_le_self _ (pow_nonneg hs _),
    hh.2, ?_,ha⟩
  unfold z
  linarith only [hh.1]

end CoulombBEC
