module

public import CoulombBEC.Damping

/-!
# Testing the exceptional part of a tagged field, with a pointwise derivative estimate
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {U : FieldFn N} {dU : Axis N → FieldFn N}

def tailBase (n : ℕ) (y : ℝ) := 1-y/((n+1:ℕ):ℝ)

def attenuatedSlope (n : ℕ) (z w : ℂ) : ℂ :=
  (tailBase n (‖z‖^2):ℂ)^n * (w * conj z + z * (-conj w))

theorem attenuated_test (h : Observable ℓ U dU) (n : ℕ) :
    Observable ℓ (fun X ↦ ((1 - tailBase n (‖U X‖^2)^(n+1):ℝ):ℂ))
      (fun a X ↦ attenuatedSlope n (U X) (dU a X)) := by
  let H : FieldFn N := fun X ↦ (tailBase n (‖U X‖^2):ℂ)
  let L : Axis N → FieldFn N := fun a X ↦ -(((n+1:ℕ):ℂ)⁻¹ *
    (dU a X * conj (U X) + U X * (-conj (dU a X))))
  have hh : Observable ℓ H L := by
    apply ((Observable.constant ℓ 1).sub ((h.mul h.conjugate).scale (((n+1:ℕ):ℝ)⁻¹))).congr
    · intro X
      simp only [H,tailBase,Complex.mul_conj',Complex.ofReal_one,Complex.ofReal_sub,
        Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_inv,inv_mul_eq_div]
    intro a X
    simp [L]
  apply ((Observable.constant ℓ 1).sub (hh.pow (n+1))).congr
  · intro X
    simp only [H,Complex.ofReal_sub,Complex.ofReal_pow]
  intro a X
  simp only [H,L,Nat.add_sub_cancel,attenuatedSlope]
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  ring

theorem attenuated_slope_bound {n : ℕ} {z w : ℂ} (hu : ‖z‖^2 ≤ ((n+1:ℕ):ℝ)) :
    ‖z‖ * ‖attenuatedSlope n z w‖ ≤
      2 * (1 - tailBase n (‖z‖^2)^(n+1)) * ‖w‖ := by
  obtain ⟨hs,-,-,-,-,-,he⟩ := damping_bounds n (sq_nonneg _) hu
  change 0 ≤ tailBase n (‖z‖^2) at hs
  have hh := norm_add_le (w * conj z) (z * (-conj w))
  rw [attenuatedSlope,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  have hz := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (pow_nonneg hs n))
    (norm_nonneg z)
  refine hz.trans ?_
  simp only [norm_mul,norm_neg,RCLike.norm_conj]
  change ‖z‖^2 * tailBase n (‖z‖^2)^n ≤ 1 - tailBase n (‖z‖^2)^(n+1) at he
  linear_combination 2 * ‖w‖ * he

structure TailTest (ℓ : ℝ) (U : FieldFn N) (dU : Axis N → FieldFn N)
    (s : Torus N → ℝ) (V : FieldFn N) (dV : Axis N → FieldFn N) : Prop where
  obs : Observable ℓ V dV
  cont : Continuous s
  nonneg : ∀ X, 0 ≤ s X
  small : ∀ X, s X ≤ 1
  limit : ∀ X, s X ≤ ‖U X‖^2
  lower : ∀ X, ‖U X‖^2 ≤ (1 + ‖U X‖^2) * s X
  eq : ∀ X, V X = (s X:ℂ) * U X
  bound : ∀ a X, ‖dV a X‖ ≤ 3 * s X * ‖dU a X‖

theorem Observable.tail_test (h : Observable ℓ U dU) :
    ∃ s V dV, TailTest ℓ U dU s V dV := by
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image (h.cont.1.norm.pow 2).continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt C
  have hu (X : Torus N) : ‖U X‖^2 ≤ ((n+1:ℕ):ℝ) :=
    (hC (Set.mem_image_of_mem _ (Set.mem_univ X))).trans (hn.le.trans
      (Nat.cast_le.mpr (Nat.le_succ n)))
  let s (X : Torus N) := 1 - tailBase n (‖U X‖^2)^(n+1)
  have he (X : Torus N) := damping_bounds n (sq_nonneg _) (hu X)
  have hs (X : Torus N) : 0 ≤ s X := (he X).2.2.1
  refine ⟨s,_,_,(attenuated_test h n).mul h,?_,hs,
    (fun X ↦ (he X).2.2.2.1),(fun X ↦ (he X).2.2.2.2.1),
    (fun X ↦ (he X).2.2.2.2.2.1),(fun _ ↦ rfl),?_⟩
  · exact continuous_const.sub ((continuous_const.sub
      ((h.cont.1.norm.pow 2).div_const _)).pow _)
  intro a X
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs X)]
  have hx := attenuated_slope_bound (w := dU a X) (hu X)
  unfold s
  linarith only [hx]

end CoulombBEC
