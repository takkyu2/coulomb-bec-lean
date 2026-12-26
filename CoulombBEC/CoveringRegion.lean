module

public import CoulombBEC.TransferBudget

/-!
# Normalized occupancy and entropy on a union of supports
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

def roof (S : A → Prop) (U : ℝ) (x : A) := U * flag (S x)

open Classical in
def inside (S : A → Prop) (Y : Family N A) := univ.filter fun i ↦ S (Y i)

@[simp] theorem inside_iff (S : A → Prop) (Y : Family N A) (i : Fin N) :
    i ∈ inside S Y ↔ S (Y i) := by
  classical
  simp [inside]

theorem roof_nn (S : A → Prop) {U : ℝ} (h : 0 ≤ U) (x : A) : 0 ≤ roof S U x :=
  mul_nonneg h (flag_nn _)

theorem roof_le (S : A → Prop) {U : ℝ} (h : 0 ≤ U) (x : A) : roof S U x ≤ U :=
  mul_le_of_le_one_right h (flag_le _)

theorem roof_tab (S : A → Prop) (U : ℝ) (Y : Family N A) (d : Tags N A) :
    tab (roof S U) d Y = U * (∑ i ∈ inside S Y, d Y i) / N := by
  classical
  rw [tab,expect_eq_sum_div_card,card_univ,Fintype.card_fin,inside,mul_sum,sum_filter]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : S (Y i) <;> simp [roof,flag,h]

theorem roof_crowd (S : A → Prop) (U : ℝ) (Y : Family N A) :
    crowd (roof S U) Y = U * (inside S Y).card / N := by
  simpa [tab,crowd] using roof_tab S U Y (fun _ _ ↦ 1)

structure Cover (R : Family N A → Prop) (u : A → ℝ) (S : A → Prop) (U M : ℝ) : Prop where
  positive : 0 ≤ U
  below : ∀ x, u x ≤ roof S U x
  bound : ∀ Y, R Y → crowd (roof S U) Y ≤ M

end Turn

end CoulombBEC
