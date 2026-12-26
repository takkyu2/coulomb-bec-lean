module

public import CoulombBEC.HomogeneousJump

/-!
# Localizing a displacement estimate on any fixed face
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [AddCommGroup A] [Fintype A] {u : A → ℝ} {f : Family N A → ℝ}

def validStep (u : A → ℝ) (r : A) := ∃ x, u x*u (x+r) ≠ 0

theorem edge_hom_le (hu : ∀ x, 0 ≤ u x) (hu1 : (𝔼 x,u x) = 1)
    {H : Test N A} (hh : Uniform H) {C : ℝ}
    (hc : ∀ r, validStep u r → byStep H r ≤ C) :
    edge u u (relative H) ≤ C := by
  rw [edge_hom u hh]
  calc
    _ ≤ 𝔼 r, overlap u r * C := by
      refine expect_le_expect fun r _ ↦ ?_
      by_cases h : validStep u r
      · exact mul_le_mul_of_nonneg_left (hc r h) (Finset.expect_nonneg fun _ _ ↦
          mul_nonneg (hu _) (hu _))
      have he : ∀ x, u x*u (x+r) = 0 := fun x ↦ not_not.mp fun a ↦ h ⟨x,a⟩
      simp [overlap,he]
    _ = _ := by rw [← expect_mul,overlap_one hu1,one_mul]

def flow (Y : Family N A) (i : Fin N) (r : A) := change Y (i,Y i+r)
def diff (f : Family N A → ℝ) : Test N A := fun Y i r ↦ f Y - f (flow Y i r)

omit [Fintype A] in
theorem flow_add (Y : Family N A) (x : A) (i : Fin N) (r : A) :
    flow (Y+fun _ ↦ x) i r = flow Y i r + fun _ ↦ x := by
  funext k
  by_cases h : k = i
  · subst k
    simp [flow,change,add_right_comm]
  simp [flow,change,h]

omit [Fintype A] in
theorem relative_diff (f : Family N A → ℝ) : relative (diff f) = drop f := by
  funext Y p
  simp [relative,diff,drop,flow]

omit [Fintype A] in
theorem uniform_diff (hf : ∀ Y x, f (Y+fun _ ↦ x) = f Y) : Uniform (diff f) := by
  intro Y x i r
  simp only [diff,flow_add,hf]

end Turn

end CoulombBEC
