module

public import CoulombBEC.ExponentialFees

/-!
# Weighted observations of the full path, with a second moment budget
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ} {j : PathGrid b τ}

theorem avg_const (j : PathGrid b τ) (E a : ℝ) :
    j.average E (fun _ ↦ a) = a * j.average E (fun _ ↦ 1) := by
  simpa only [mul_one] using j.avg_scale E a (fun _ ↦ 1)

theorem avg_finset {ι : Type} (j : PathGrid b τ) (E : ℝ)
    (s : Finset ι) (F : ι → j.Path → ℝ) :
    j.average E (fun p ↦ ∑ i ∈ s, F i p) = ∑ i ∈ s, j.average E (F i) := by
  simp only [average,mul_sum,expect_eq_sum_div_card,← sum_div]
  rw [sum_comm]

structure Light (j : PathGrid b τ) (E : ℝ) : Prop where
  valid : j.Valid E
  pos : 0 < τ
  mass : j.average E (fun _ ↦ 1) ≤ 2


structure Tilt (j : PathGrid b τ) where
  orig : ℝ
  weight : j.Path → ℝ
  nn : ∀ p, 0 ≤ weight p
  square : j.average orig (fun p ↦ weight p ^ 2) ≤ 2

def survey (j : PathGrid b τ) (E : j.Tilt) (X : j.Path → ℝ) :=
  j.average E.orig fun p ↦ E.weight p * X p

def event (j : PathGrid b τ) (E : j.Tilt) (P : j.Path → Prop) :=
  j.survey E fun p ↦ flag (P p)

theorem survey_scale (j : PathGrid b τ) (E : j.Tilt) (a : ℝ) (X : j.Path → ℝ) :
    j.survey E (fun p ↦ a * X p) = a * j.survey E X := by
  simp only [survey,mul_left_comm _ a,avg_scale]

theorem survey_add (j : PathGrid b τ) (E : j.Tilt) (X Y : j.Path → ℝ) :
    j.survey E (fun p ↦ X p + Y p) = j.survey E X + j.survey E Y := by
  simp only [survey,mul_add,avg_add]

theorem survey_const (j : PathGrid b τ) (E : j.Tilt) (a : ℝ) :
    j.survey E (fun _ ↦ a) = a * j.survey E (fun _ ↦ 1) := by
  simpa only [mul_one] using j.survey_scale E a (fun _ ↦ 1)

theorem survey_finset {ι : Type} (j : PathGrid b τ) (E : j.Tilt)
    (s : Finset ι) (F : ι → j.Path → ℝ) :
    j.survey E (fun p ↦ ∑ i ∈ s, F i p) = ∑ i ∈ s, j.survey E (F i) := by
  simp only [survey,mul_sum,avg_finset]

structure Soft (j : PathGrid b τ) (E : j.Tilt) : Prop where
  raw : j.Light E.orig

namespace Soft

variable {E : j.Tilt} {X Y : j.Path → ℝ} (h : j.Soft E)

include h

theorem valid : j.Valid E.orig := h.raw.valid
theorem pos : 0 < τ := h.raw.pos

theorem nn (hx : ∀ p, 0 ≤ X p) : 0 ≤ j.survey E X := Finset.expect_nonneg fun p _ ↦
  mul_nonneg (h.valid.positive h.pos p).le (mul_nonneg (E.nn p) (hx p))

theorem mono (he : ∀ p, X p ≤ Y p) : j.survey E X ≤ j.survey E Y :=
  h.valid.mono h.pos fun p ↦ mul_le_mul_of_nonneg_left (he p) (E.nn p)

end Soft

end PathGrid

end CoulombBEC
