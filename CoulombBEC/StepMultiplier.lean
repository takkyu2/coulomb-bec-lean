module

public import CoulombBEC.StepControl

/-!
# Bounded fitted increments for the active displacements of a face
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [AddCommGroup A] [Fintype A] {u : A → ℝ} {f : Family N A → ℝ}

def distance (f : Family N A → ℝ) (r : A) := 𝔼 i, 𝔼 Y, (diff f Y i r)^2
def miss (f : Family N A → ℝ) (r : A) (a : Tags N A) :=
  𝔼 i, 𝔼 Y, (diff f Y i r - a Y i * f Y)^2

structure Profile (f : Family N A → ℝ) (r : A) (a : Tags N A) (δ c X : ℝ) : Prop where
  uniform : ∀ Y x i, a (Y+fun _ ↦ x) i = a Y i
  bounded : ∀ Y i, |a Y i| ≤ δ
  vary : ∀ Y i (q : Move N A), i ≠ q.1 → |a Y i - a (change Y q) i| ≤ c
  error : miss f r a ≤ X

theorem jump_uniform (hu : ∀ x, 0 ≤ u x) (hu1 : (𝔼 x,u x) = 1)
    (hf : ∀ Y x, f (Y+fun _ ↦ x) = f Y) {C : ℝ}
    (hc : ∀ r, validStep u r → distance f r ≤ C) :
    jump u u f ≤ C := by
  let H := fun Y i r ↦ (diff f Y i r)^2
  have hh : Uniform H := by
    intro Y x i r
    dsimp only [H]
    rw [uniform_diff hf Y x i r]
  have he := edge_hom_le hu hu1 hh hc
  have ht (Y : Family N A) (p : Move N A) : relative H Y p = (drop f Y p)^2 := by
    change (relative (diff f) Y p)^2 = _
    rw [relative_diff]
  simp_rw [show relative H = _ from funext (fun Y ↦ funext (ht Y))] at he
  exact he

omit [Fintype A] in
theorem move_step {Y : Family N A} {p : Move N A} (hp : toll u u Y p ≠ 0) :
    validStep u (p.2-Y p.1) := ⟨Y p.1, by simpa using (show u (Y p.1) * u p.2 ≠ 0 from hp)⟩

end Turn

end CoulombBEC
