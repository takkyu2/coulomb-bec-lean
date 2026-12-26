module

public import CoulombBEC.GridSymmetry
public import CoulombBEC.ReturningWave
public import CoulombBEC.TransferSlot

/-!
# Label permutations and uniform translation on the exact landing amplitude
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

theorem cap_perm (b : Box) (ρ : ℝ) {m : ℕ+} (σ : Equiv.Perm (Fin b.N)) (z : Sites b.N m) :
    cappedEnergy b ρ (meshConfig (z ∘ σ)) = cappedEnergy b ρ (meshConfig z) := by
  simp only [cappedEnergy,pairPotential]
  congr 1
  apply Fintype.sum_equiv σ
  intro i
  rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ (σ i))]
  congr 1
  exact Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)

theorem free_perm (ℓ s : ℝ) {m : ℕ+} {N : ℕ} (σ : Equiv.Perm (Fin N)) (x y : Sites N m) :
    gridFree ℓ s m (x ∘ σ) (y ∘ σ) = gridFree ℓ s m x y := by
  rw [grid_free_formula,grid_free_formula]
  exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)

theorem Valid.row_perm (h : j.Valid E) (σ : Equiv.Perm (Fin b.N)) (Y : j.Point)
    (x : j.Tracks) : j.row E (Y ∘ σ) (x ∘ σ) = j.row E Y x := by
  have he (t) : bringHome (Y ∘ σ) (x ∘ σ) t = bringHome Y x t ∘ σ := by
    funext i
    simp only [home_eq,Function.comp_apply]
  unfold row weight ensemble bridgeChain
  rw [bridge_factor,bridge_factor]
  simp only [he,h.1.symmetric,gridWeight,capWeight,cap_perm,free_perm]

theorem Valid.bosonic (h : j.Valid E) : Turn.Bosonic (j.arrival E) := by
  intro σ Y
  apply mul_right_cancel₀ (h.1.pos Y).ne'
  rw [← marginal_eq,← h.1.symmetric σ Y,← marginal_eq]
  symm
  exact Fintype.expect_equiv (Equiv.arrowCongr σ.symm (Equiv.refl j.Track)) _ _
    (fun x ↦ (h.row_perm σ Y x).symm)

theorem Valid.landing_shift (h : j.Valid E) (Y : j.Point) (a : j.Vertex) :
    j.arrival E (Y + fun _ ↦ a) = j.arrival E Y := by
  apply mul_right_cancel₀ (h.1.pos Y).ne'
  rw [← marginal_eq,← h.1.homogeneous a Y,← marginal_eq,atEnd,h.row_shift,atEnd]

end PathGrid

end CoulombBEC
