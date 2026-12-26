module

public import CoulombBEC.Tapping

/-!
# Testing the charge equation with a fixed spatial cutoff
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J : Type} [Fintype I] [Fintype J] {P : J → J → ℝ}
    {a : I → ℝ} {r : I → J → ℝ} {f h g v : J → ℝ}
variable [DecidableEq J] {μ χ : J → ℝ} {s : I → ℝ} {D : ℝ}

namespace TapNet
variable (n : TapNet P f a r)
include n

theorem cap_total : placedMass f (nodeValue P f a r) ≤ ∑ y, f y :=
  sum_le_sum fun y _ ↦ mul_le_of_le_one_right (n.source y)
    (sub_le_self _ (n.strict y).1.le)

omit n in
theorem weighted_tap (χ : J → ℝ) :
    ∑ y, χ y * tapAction a r (nodeValue P f a r) y =
      ∑ i, a i^2 * tapValue r (nodeValue P f a r) i * tapValue r χ i := by
  simp only [tapAction,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show tapValue r χ i = ∑ z, r i z^2 * χ z from rfl,mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  ring

theorem barrier (hχ : ∀ y, χ y * f y = f y)
    (hc : ∀ y, networkL P χ y + f y ≤ D * μ y)
    (hs : ∀ i, a i^2 * tapValue r χ i ≤ s i) (hp : ∀ y, 0 ≤ χ y) :
    ∑ y, f y ≤ D * (∑ y, μ y * nodeValue P f a r y) + ∑ i, s i := by
  let h := nodeValue P f a r
  have he (y) : f y = h y * f y + χ y * networkL P h y + χ y * tapAction a r h y := by
    have hh : f y * (1-h y) - tapAction a r h y = networkL P h y := n.imbalance y
    rw [← hh,mul_sub,← mul_assoc,hχ]
    ring
  have hh := sum_congr (show (univ : Finset J) = univ from rfl) fun y _ ↦ he y
  rw [sum_add_distrib,sum_add_distrib,network_exchange n.symm] at hh
  have hw : (∑ y, χ y * tapAction a r h y) = ∑ i, a i^2 * tapValue r h i * tapValue r χ i :=
    weighted_tap χ
  rw [hw,← sum_add_distrib] at hh
  rw [hh,mul_sum]
  apply add_le_add
  · refine sum_le_sum fun y _ ↦ ?_
    have ht : 0 < h y := (n.strict y).1
    linarith only [mul_le_mul_of_nonneg_left (hc y) ht.le]
  · refine sum_le_sum fun i _ ↦ ?_
    have ht : 0 ≤ tapValue r χ i :=
      sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (hp _)
    rw [mul_right_comm]
    exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) ht) (n.tap_bounds i).2).trans
      (hs i)

end TapNet

end CoulombBEC
