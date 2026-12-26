module

public import CoulombBEC.TransferExpansion

/-!
# Commuting the common population restriction through two tagged insertions
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {R : Family N A → Prop} {u v : A → ℝ}

theorem Preserves.single_eq (h : Preserves R (toll u v)) (c : Tags N A)
    (f : Family N A → ℝ) :
    restrict R (single u v (mark f c)) = single u v (mark (restrict R f) c) := by
  funext Y
  rw [restrict,single,mul_expect,single]
  refine expect_congr rfl fun p _ ↦ ?_
  by_cases hp : toll u v Y p = 0
  · rw [hp,zero_mul,zero_mul,mul_zero]
  rw [mark,mark,restrict,propext (h Y p hp)]
  ring

theorem Preserves.twice_eq (h : Preserves R (toll u v)) (hd : ∀ x, u x*v x = 0)
    (c : Twins N A) (f : Family N A → ℝ) :
    restrict R (double u v (marks f c)) = double u v (marks (restrict R f) c) := by
  funext Y
  simp only [restrict,double,marks,mul_expect]
  refine expect_congr rfl fun p _ ↦ expect_congr rfl fun q _ ↦ ?_
  rw [← mul_assoc (toll u v Y p * _) (flag _),← toll_chain hd,
    ← mul_assoc (toll u v Y p * _) (flag _),← toll_chain hd]
  by_cases hp : toll u v Y p = 0
  · simp only [hp,zero_mul,mul_zero]
  by_cases hq : toll u v (change Y p) q = 0
  · simp only [hq,zero_mul,mul_zero]
  rw [propext (h (change Y p) q hq),propext (h Y p hp)]
  ring

theorem Lives.marked {f : Family N A → ℝ} (hf : Lives R f)
    (h : Preserves R (toll u v)) (c : Tags N A) : Lives R (single u v (mark f c)) := by
  have he := h.single_eq c f
  rw [hf.same] at he
  exact he ▸ restricted R _

end Turn

end CoulombBEC
