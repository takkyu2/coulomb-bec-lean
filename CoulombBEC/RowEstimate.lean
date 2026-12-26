module

public import CoulombBEC.WeightedEstimate

/-!
# Summing field estimates before taking their common squared norm
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ι κ : Type*} [Fintype κ] {s : Finset ι} {U V : κ → ℂ} {w v : κ → ℝ} {A B C : ℝ}

def RowEstimate (U : κ → ℂ) (w : κ → ℝ) (A : ℝ) :=
  ∃ b : κ → ℝ, (∀ a, WeightedEstimate (U a) (w a) (b a)) ∧ ∑ a, b a ≤ A

namespace RowEstimate

theorem add (h : RowEstimate U w A) (g : RowEstimate V v B) :
    RowEstimate (fun a ↦ U a + V a) (fun a ↦ w a + v a) (A+B) := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨d,hd,hf⟩ := g
  refine ⟨fun a ↦ b a + d a,fun a ↦ (hb a).add (hd a),?_⟩
  rw [sum_add_distrib]
  exact add_le_add he hf

theorem sum {F : ι → κ → ℂ} {W : ι → κ → ℝ} {D : ι → ℝ}
    (h : ∀ i ∈ s, RowEstimate (F i) (W i) (D i)) :
    RowEstimate (fun a ↦ ∑ i ∈ s, F i a) (fun a ↦ ∑ i ∈ s, W i a) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0,fun _ r _ ↦ by simp,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem square (h : RowEstimate U w A) (hc : 0 < C) (hw : ∀ a, w a ≤ C) :
    ∑ a, ‖U a‖^2 ≤ C*A := by
  obtain ⟨b,hb,he⟩ := h
  refine (sum_le_sum (s := univ) fun a _ ↦ ((hb a).mono (hw a) le_rfl).square hc).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left he hc.le

end RowEstimate

end CoulombBEC
