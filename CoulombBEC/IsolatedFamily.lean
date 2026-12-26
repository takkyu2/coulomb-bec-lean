module

public import CoulombBEC.Separation

/-!
# Influence of a single isolated pair on each label
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}
variable {δ : ℝ} {s : Finset (Fin N × Fin N)} {e f : Fin N × Fin N}

def reach (ℓ : ℝ) (X : Torus N) (e : Fin N × Fin N) (k : Fin N) :=
  if k = e.1 then 1 else sep ℓ e.1 e.2 X / sep ℓ e.1 k X

def influence (ℓ : ℝ) (X : Torus N) (e : Fin N × Fin N) (k : Fin N) :=
  reach ℓ X e k ^ 5

def FamilyAt (ℓ σ δ : ℝ) (X : Torus N) (s : Finset (Fin N × Fin N)) :=
  ∀ e ∈ s, Isolated ℓ σ e.1 e.2 X ∧ sep ℓ e.1 e.2 X ≤ δ

theorem reach_nn (hl : 0 < ℓ) (X : Torus N) (e : Fin N × Fin N) (k : Fin N) :
    0 ≤ reach ℓ X e k := by
  unfold reach
  split
  · exact zero_le_one
  exact div_nonneg (sep_nn hl _ _ _) (sep_nn hl _ _ _)

theorem influence_nn (hl : 0 < ℓ) (X : Torus N) (e : Fin N × Fin N) (k : Fin N) :
    0 ≤ influence ℓ X e k := pow_nonneg (reach_nn hl X e k) 5

@[simp] theorem reach_root (ℓ : ℝ) (X : Torus N) (e : Fin N × Fin N) :
    reach ℓ X e e.1 = 1 := ite_eq_left rfl

namespace Isolated

variable (h : Isolated ℓ σ i j X)
include h

theorem partner : reach ℓ X (i,j) j = 1 := by
  simp [reach,h.ne.symm,h.pos.ne']

theorem nearest (hk : k ≠ i) : sep ℓ i j X ≤ sep ℓ i k X := by
  by_cases hh : k = j
  · exact hh ▸ le_rfl
  linarith [h.distant (mem_spectators.mpr ⟨hh,hk⟩),h.pos]

theorem unit_reach (k : Fin N) : reach ℓ X (i,j) k ≤ 1 := by
  by_cases hh : k = i
  · simp [hh,reach]
  change (if k = i then 1 else sep ℓ i j X / sep ℓ i k X) ≤ 1
  rw [ite_eq_right hh]
  exact (div_le_one (h.pos.trans_le (h.nearest hh))).mpr (h.nearest hh)

theorem row_four : ∑ k, reach ℓ X (i,j) k ^ 4 ≤ 3 := by
  rw [← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨h.ne.symm,mem_univ j⟩),
    h.partner,show reach ℓ X (i,j) i = 1 from reach_root ℓ X (i,j)]
  have he (k) (hk : k ∈ spectators i j) :
      reach ℓ X (i,j) k ^ 4 = (sep ℓ i j X / sep ℓ i k X)^4 := by
    simp [reach,(mem_spectators.mp hk).2]
  rw [← spectators,sum_congr (s₁ := spectators i j) rfl he]
  linarith [h.sum_ratios]

theorem row_five : ∑ k, influence ℓ X (i,j) k ≤ 3 := by
  refine le_trans (sum_le_sum fun k _ ↦ ?_) h.row_four
  rw [influence,pow_succ]
  exact mul_le_of_le_one_right (by positivity) (h.unit_reach k)

end Isolated

end CoulombBEC
