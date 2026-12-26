module

public import CoulombBEC.StepMultiplier

/-!
# Selecting displacement models before averaging their localized errors
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [AddCommGroup A] [Fintype A] {u : A → ℝ} {f : Family N A → ℝ}

variable {δ c X : ℝ}

def CoversSteps (u : A → ℝ) (f : Family N A → ℝ) (δ c X : ℝ) :=
  ∀ r, validStep u r → ∃ a : Tags N A, Profile f r a δ c X

theorem CoversSteps.fitted (h : CoversSteps u f δ c X) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hu : ∀ x, 0 ≤ u x) (hu1 : (𝔼 x,u x) = 1)
    (hf : ∀ Y x, f (Y+fun _ ↦ x) = f Y) :
    ∃ a : Kernel N A, Adapted u a δ c ∧ errorMean u f a ≤ X := by
  classical
  have he (r : A) : ∃ a : Tags N A, (∀ Y x i, a (Y+fun _ ↦ x) i = a Y i) ∧
      (validStep u r → Profile f r a δ c X) := by
    by_cases hr : validStep u r
    · obtain ⟨a,ha⟩ := h r hr
      exact ⟨a,ha.uniform,fun _ ↦ ha⟩
    exact ⟨fun _ _ ↦ 0,fun _ _ _ ↦ rfl,fun hh ↦ (hr hh).elim⟩
  choose b hb ha using he
  let a := relative (fun Y i r ↦ b r Y i)
  refine ⟨a,⟨hδ,hc,fun Y p hp ↦ (ha _ (move_step hp)).bounded Y p.1,?_⟩,?_⟩
  · intro Y p q hi hp
    dsimp only [a,relative]
    rw [fixed hi]
    exact (ha _ (move_step hp)).vary Y p.1 q hi
  let H := fun Y i r ↦ (diff f Y i r - b r Y i * f Y)^2
  have hh : Uniform H := by
    intro Y x i r
    dsimp only [H]
    rw [uniform_diff hf Y x i r,hb,hf]
  have ht : relative H = fun Y p ↦ (residual f a Y p)^2 := by
    funext Y p
    change (relative (diff f) Y p - a Y p * f Y)^2 = _
    rw [relative_diff]
    rfl
  rw [errorMean,← ht]
  exact edge_hom_le hu hu1 hh fun r hr ↦ (ha r hr).error

end Turn

end CoulombBEC
