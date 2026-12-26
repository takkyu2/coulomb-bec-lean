module

public import CoulombBEC.IncidentSquare

/-!
# Addition and domination of upper bounds for integrable fields
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℝ} {A B : ℝ}

def IntBudget (μ : Measure Y) (f : Y → ℝ) (A : ℝ) : Prop :=
  Integrable f μ ∧ (∫ y, f y ∂μ) ≤ A

namespace IntBudget

theorem weaken (h : IntBudget μ f A) (he : A ≤ B) : IntBudget μ f B :=
  ⟨h.1,h.2.trans he⟩

theorem add (h : IntBudget μ f A) (h' : IntBudget μ g B) :
    IntBudget μ (fun y ↦ f y + g y) (A+B) := by
  refine ⟨h.1.add h'.1,?_⟩
  rw [integral_add h.1 h'.1]
  exact add_le_add h.2 h'.2

theorem scale (h : IntBudget μ f A) {c : ℝ} (hc : 0 ≤ c) :
    IntBudget μ (fun y ↦ c * f y) (c*A) := by
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 hc

theorem divide (h : IntBudget μ f A) {c : ℝ} (hc : 0 ≤ c) :
    IntBudget μ (fun y ↦ f y / c) (A/c) := by
  simpa only [inv_mul_eq_div] using h.scale (inv_nonneg.mpr hc)

theorem mono_ae (h : IntBudget μ f A) (hg : AEStronglyMeasurable g μ)
    (he : ∀ᵐ y ∂μ, 0 ≤ g y ∧ g y ≤ f y) : IntBudget μ g A := by
  have hi := h.1.mono' hg (he.mono fun y hy ↦ by rw [Real.norm_of_nonneg hy.1]; exact hy.2)
  exact ⟨hi,(integral_mono_ae hi h.1 (he.mono fun _ hy ↦ hy.2)).trans h.2⟩

theorem mono (h : IntBudget μ f A) (hg : Measurable g)
    (hn : ∀ y, 0 ≤ g y) (he : ∀ y, g y ≤ f y) : IntBudget μ g A :=
  h.mono_ae hg.aestronglyMeasurable (Eventually.of_forall fun y ↦ ⟨hn y,he y⟩)

theorem sum {ι : Type*} {s : Finset ι} {u : ι → Y → ℝ} {C : ι → ℝ}
    (h : ∀ i ∈ s, IntBudget μ (u i) (C i)) :
    IntBudget μ (fun y ↦ ∑ i ∈ s, u i y) (∑ i ∈ s, C i) := by
  refine ⟨integrable_finsetSum _ (fun i hi ↦ (h i hi).1),?_⟩
  rw [integral_finsetSum _ (fun i hi ↦ (h i hi).1)]
  exact sum_le_sum fun i hi ↦ (h i hi).2

theorem repeated {ι : Type*} {s : Finset ι} {u : ι → Y → ℝ}
    (h : ∀ i ∈ s, IntBudget μ (u i) A) :
    IntBudget μ (fun y ↦ ∑ i ∈ s, u i y) (s.card * A) := by
  simpa only [sum_const,nsmul_eq_mul] using sum (C := fun _ ↦ A) h

end IntBudget

end CoulombBEC
