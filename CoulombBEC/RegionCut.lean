module

public import CoulombBEC.CoveringRegion
public import CoulombBEC.JumpTail

/-!
# A common population restriction invariant under all within-region moves
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

def zone (S : A → Prop) (U M : ℝ) (Y : Family N A) := crowd (roof S U) Y ≤ M

variable {u v : A → ℝ} {S : A → Prop} {U M : ℝ}

theorem zone_symmetric (S : A → Prop) (U M : ℝ) (σ : Equiv.Perm (Fin N)) (Y : Family N A) :
    zone S U M (Y ∘ σ) ↔ zone S U M Y := by
  have he : crowd (roof S U) (Y ∘ σ) = crowd (roof S U) Y :=
    Fintype.expect_equiv σ _ _ (fun _ ↦ rfl)
  rw [zone,zone,he]

theorem roof_live (hu : ∀ x, 0 ≤ u x) {L : ℝ} (he : ∀ x, u x ≤ L*roof S U x)
    {x : A} (hx : u x ≠ 0) : roof S U x = U := by
  by_cases hs : S x
  · rw [roof,flag_yes hs,mul_one]
  have hh := he x
  rw [roof,flag_no hs,mul_zero,mul_zero] at hh
  exact (hx (le_antisymm hh (hu x))).elim

theorem zone_stable {L : ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (he : ∀ x, u x ≤ L*roof S U x) (hg : ∀ x, v x ≤ L*roof S U x) (M : ℝ) :
    Preserves (N:=N) (zone S U M) (toll u v) := by
  intro Y p hp
  have ht : crowd (roof S U) (change Y p) = crowd (roof S U) Y := by
    refine expect_congr rfl fun i _ ↦ ?_
    by_cases hi : i = p.1
    · subst i
      rw [changed,roof_live hu he (right_ne_zero_of_mul hp),roof_live hv hg (left_ne_zero_of_mul hp)]
    rw [fixed hi]
  rw [zone,zone,ht]

end Turn

end CoulombBEC
