module

public import CoulombBEC.JumpIdentity

/-!
# Removing a population cutoff without loss of the low-frequency gain
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] [Nonempty A] {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}

def excluded (R : Family N A → Prop) (u : A → ℝ) (f : Family N A → ℝ) :=
  𝔼 Y, flag (¬ R Y) * (crowd u Y * f Y^2)

theorem self_jump (hu : (𝔼 x,u x) = 1) (f : Family N A → ℝ) :
    jump u u f = 2 * localVar u f := by
  rw [jump_id hu hu]
  simp only [gap,sub_self,zero_pow (by decide : 2 ≠ 0)]
  simp [two_mul]

omit [Nonempty A] in
theorem Cut.excluded_form (h : Cut R u v M)
    (f : Family N A → ℝ) :
    bracket f (shift u v f) = bracket (restrict R f) (shift u v (restrict R f)) +
      bracket (restrict (fun Y ↦ ¬R Y) f) (shift u v (restrict (fun Y ↦ ¬R Y) f)) := by
  rw [← edge_pair,← edge_pair,← edge_pair,edge,edge,edge,← expect_add_distrib]
  refine expect_congr rfl fun Y _ ↦ ?_
  rw [← expect_add_distrib]
  refine expect_congr rfl fun p _ ↦ ?_
  by_cases ht : toll u v Y p = 0
  · simp [ht]
  by_cases hy : R Y
  · simp [restrict,propext (h.stable Y p ht),hy,flag]
  simp [restrict,propext (h.stable Y p ht),hy,flag]

theorem Clamp.gap_split (h : Clamp R u v M) (f : Family N A → ℝ) :
    gap u v f = gap u v (restrict R f) + gap u v (restrict (fun Y ↦ ¬R Y) f) := by
  rw [gap_id,gap_id,gap_id,h.sourceCut.excluded_form f,h.targetCut.excluded_form f,
    h.toCut.excluded_form f]
  ring

theorem self_upper (hp : ∀ x, 0 ≤ u x) (hu : (𝔼 x,u x) = 1) (f : Family N A → ℝ) :
    bracket f (shift u u f) ≤ (𝔼 Y, crowd u Y * f Y^2) := by
  have hh : 0 ≤ jump u u f := Finset.expect_nonneg fun Y _ ↦ Finset.expect_nonneg fun p _ ↦
    mul_nonneg (toll_nn hp hp Y p) (sq_nonneg _)
  rw [self_jump hu,localVar] at hh
  linarith only [hh]

theorem Clamp.gap_tail (h : Clamp R u v M) (hu : (𝔼 x,u x) = 1)
    (hv : (𝔼 x,v x) = 1) {f : Family N A → ℝ} (hf : ∀ Y, 0 ≤ f Y) :
    gap u v f ≤ gap u v (restrict R f) + (excluded R u f + excluded R v f) := by
  let g := restrict (fun Y ↦ ¬ R Y) f
  have hg : ∀ Y, 0 ≤ g Y := fun Y ↦ mul_nonneg (flag_nn _) (hf Y)
  have he (w : A → ℝ) : (𝔼 Y, crowd w Y * g Y^2) = excluded R w f := by
    refine expect_congr rfl fun Y _ ↦ ?_
    by_cases hr : R Y <;> simp [g,restrict,hr,flag]
  have hn : 0 ≤ bracket g (shift u v g) := Finset.expect_nonneg fun Y _ ↦
    mul_nonneg (hg Y) (Finset.expect_nonneg fun p _ ↦
      mul_nonneg (toll_nn h.start h.finish Y p) (hg _))
  rw [h.gap_split f]
  apply add_le_add le_rfl
  change gap u v g ≤ _
  rw [gap_id,← he,← he]
  linarith only [hn,self_upper h.start hu g,self_upper h.finish hv g]

end Turn

end CoulombBEC
