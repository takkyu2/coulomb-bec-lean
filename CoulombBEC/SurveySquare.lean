module

public import CoulombBEC.TestedEnsemble

/-!
# Carrying rare events and exponential moments through a change of density
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ} {j : PathGrid b τ}

namespace Soft

variable {E : j.Tilt} {a : ℝ} {X : j.Path → ℝ} (h : j.Soft E)

include h

theorem geometric (u : ℝ) (hu : 0 < u) (hx : j.average E.orig (fun p ↦ X p^2) ≤ u^2) :
    j.survey E X ≤ 2*u := by
  have ht : ∀ p, 2*u*(E.weight p*X p) ≤ u^2*E.weight p^2 + X p^2 := fun p ↦ by
    linarith only [sq_nonneg (u*E.weight p-X p)]
  have he := h.valid.mono h.pos ht
  rw [avg_scale,avg_add,avg_scale] at he
  unfold survey
  apply le_of_mul_le_mul_left _ (show 0 < 2*u by positivity)
  linarith only [he,hx,mul_le_mul_of_nonneg_left E.square (sq_nonneg u),sq_nonneg u]

theorem ceiling (ha : 2 ≤ a) (hx : j.average E.orig (fun p ↦ X p^2) ≤ a) :
    j.survey E X ≤ a := by
  have ht : ∀ p, 2*(E.weight p*X p) ≤ E.weight p^2 + X p^2 := fun p ↦ by
    linarith only [sq_nonneg (E.weight p-X p)]
  have he := h.valid.mono h.pos ht
  rw [avg_scale,avg_add] at he
  unfold survey
  linarith only [he,hx,E.square,ha]

theorem mass : j.survey E (fun _ ↦ 1) ≤ 2 :=
  h.ceiling le_rfl (by simpa only [one_pow] using h.raw.mass)

theorem fewer {P : j.Path → Prop} (hp : j.chance E.orig P ≤ exp a) :
    j.event E P ≤ exp (1+a/2) := by
  have hs : ∀ p, flag (P p)^2 = flag (P p) := fun p ↦ by
    by_cases h : P p <;> simp [h]
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le)
  apply h.geometric _ (exp_pos _)
  simp only [hs]
  rw [sq,← exp_add,add_halves]
  exact hp

end Soft

end PathGrid

end CoulombBEC
