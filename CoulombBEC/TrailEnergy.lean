module

public import CoulombBEC.TrailDifference

/-!
# Two-insertion jump energy bounded by the single-insertion energy
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}
    {f : Family N A → ℝ}

theorem Cut.jump_last (h : Cut R u v M) (hf : Lives R f) :
    trail u v (fun Y p q ↦ (f (change Y p) - f (change (change Y p) q))^2) ≤ M * jump u v f := by
  rw [trail_rev,jump_rev]
  simp only [swapped]
  have ht := h.reverse.jump_first hf
  apply le_trans _ ht
  exact trail_mono h.finish h.start fun Y p q ↦ (sub_sq_comm _ _).le

theorem Cut.jump_twice (h : Cut R u v M) (hf : Lives R f) :
    trail u v (fun Y p q ↦ (f Y - f (change (change Y p) q))^2) ≤ 4*M*jump u v f := by
  have ht := trail_linear u v (fun Y p _ ↦ (f Y - f (change Y p))^2)
    (fun Y p q ↦ (f (change Y p) - f (change (change Y p) q))^2) 2 2
  apply le_trans _ (ht.le.trans _)
  · apply trail_mono h.start h.finish
    intro Y p q
    linarith only [sq_nonneg (f Y - 2*f (change Y p) + f (change (change Y p) q))]
  linarith only [h.jump_first hf,h.jump_last hf]

end Turn

end CoulombBEC
