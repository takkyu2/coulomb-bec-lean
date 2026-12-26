module

public import CoulombBEC.RefinedEndpoints

/-!
# Unnormalized event weights for the finite paths
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E : ℝ}

open Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem flag_yes {P : Prop} (hp : P) : flag P = 1 := by simp [flag,hp]
@[simp] theorem flag_no {P : Prop} (hp : ¬P) : flag P = 0 := by simp [flag,hp]
theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> simp
theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> simp
theorem flag_abs (P : Prop) : |flag P| ≤ 1 := by rw [abs_of_nonneg (flag_nn _)]; exact flag_le _
theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · rw [flag_yes hp,flag_yes (h hp)]
  · rw [flag_no hp]; exact flag_nn _

namespace PathGrid

def chance (j : PathGrid b τ) (E : ℝ) (P : j.Path → Prop) := j.average E (fun y ↦ flag (P y))

variable {j : PathGrid b τ}

theorem Valid.mono (h : j.Valid E) (hτ : 0 < τ) {G H : j.Path → ℝ}
    (hg : ∀ y, G y ≤ H y) : j.average E G ≤ j.average E H :=
  expect_le_expect fun y _ ↦ mul_le_mul_of_nonneg_left (hg y) (h.positive hτ y).le

theorem Valid.subset (h : j.Valid E) (hτ : 0 < τ) {P Q : j.Path → Prop}
    (hP : ∀ y, P y → Q y) : j.chance E P ≤ j.chance E Q :=
  h.mono hτ (fun y ↦ flag_mono (hP y))

theorem Valid.union {I : Type} [Fintype I] (h : j.Valid E) (hτ : 0 < τ)
    (P : j.Path → Prop) (Q : I → j.Path → Prop) (hP : ∀ y, P y → ∃ i, Q i y) :
    j.chance E P ≤ ∑ i, j.chance E (Q i) := by
  classical
  have ha (y : j.Path) : flag (P y) ≤ ∑ i, flag (Q i y) := by
    by_cases hp : P y
    · obtain ⟨i,hi⟩ := hP y hp
      apply le_trans _ (single_le_sum (f:=fun i ↦ flag (Q i y)) (fun _ _ ↦ flag_nn _) (mem_univ i))
      rw [flag_yes hp, flag_yes hi]
    · rw [flag_no hp]
      exact sum_nonneg fun _ _ ↦ flag_nn _
  refine (h.mono hτ ha).trans_eq ?_
  unfold chance average
  simp_rw [mul_sum]
  rw [avg_sum]

theorem Valid.markov (h : j.Valid E) (hτ : 0 < τ) (P : j.Path → Prop)
    (G : j.Path → ℝ) (M : ℝ) (hp : ∀ y, P y → M ≤ G y) :
    j.chance E P ≤ exp (-M) * j.average E (fun y ↦ exp (G y)) := by
  have hh (y) : flag (P y) ≤ exp (-M) * exp (G y) := by
    by_cases hy : P y
    · rw [flag_yes hy,← exp_add]
      exact one_le_exp (by linarith only [hp y hy])
    · rw [flag_no hy]; positivity
  refine (h.mono hτ hh).trans_eq ?_
  unfold average
  rw [mul_expect]
  exact expect_congr rfl fun _ _ ↦ by ring

end PathGrid

end CoulombBEC
