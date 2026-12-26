module

public import CoulombBEC.ReverseSelection

/-!
# Finite sums of label choices, reverse destinations and coincidence sets
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

theorem sum_cross {α β γ δ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (D : Finset δ) (f : α → β → γ → δ → ℝ) :
    (∑ i ∈ A, ∑ k ∈ B, ∑ r ∈ C, ∑ s ∈ D, f i k r s) =
      ∑ r ∈ C, ∑ s ∈ D, ∑ i ∈ A, ∑ k ∈ B, f i k r s := by
  calc
    _ = ∑ i ∈ A, ∑ r ∈ C, ∑ s ∈ D, ∑ k ∈ B, f i k r s := by
      refine sum_congr rfl (fun i _ ↦ ?_)
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm

theorem sum_charge {α β γ δ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (D : Finset δ) (f : α → β → ℝ) (g : γ → δ → α → β → ℝ)
    (hn : ∀ r ∈ C, ∀ s ∈ D, ∀ i ∈ A, ∀ k ∈ B, 0 ≤ g r s i k)
    (h : ∀ i ∈ A, ∀ k ∈ B, ∃ r ∈ C, ∃ s ∈ D, f i k ≤ g r s i k) :
    (∑ i ∈ A, ∑ k ∈ B, f i k) ≤ ∑ r ∈ C, ∑ s ∈ D, ∑ i ∈ A, ∑ k ∈ B, g r s i k := by
  rw [sum_cross]
  refine sum_le_sum (fun i hi ↦ sum_le_sum (fun k hk ↦ ?_))
  obtain ⟨r,hr,s,hs,he⟩ := h i hi k hk
  exact he.trans ((single_le_sum (f:=fun s ↦ g r s i k) (fun s hs ↦ hn r hr s hs i hi k hk)
    hs).trans (single_le_sum (f:=fun r ↦ ∑ s ∈ D, g r s i k)
      (fun r hr ↦ sum_nonneg (fun s hs ↦ hn r hr s hs i hi k hk)) hr))

namespace PathGrid

variable {b : Box} {τ e v K : ℝ} {j : PathGrid b τ}

theorem flux_finset {ι : Type} (j : PathGrid b τ) (e : ℝ) (Y : j.Point)
    (I : Finset ι) (G : ι → j.Tracks → ℝ) :
    j.flux e Y (fun x ↦ ∑ i ∈ I, G i x) = ∑ i ∈ I, j.flux e Y (G i) := by
  simp only [flux,mul_sum,expect_eq_sum_div_card,← sum_div]
  rw [sum_comm]

theorem flux_cross {ι κ : Type} (j : PathGrid b τ) (e : ℝ) (Y : j.Point)
    (I : Finset ι) (J : Finset κ) (G : ι → κ → j.Tracks → ℝ) :
    j.flux e Y (fun x ↦ ∑ i ∈ I, ∑ k ∈ J, G i k x) =
      ∑ i ∈ I, ∑ k ∈ J, j.flux e Y (G i k) := by simp_rw [flux_finset]

theorem flux_nn (h : j.Valid e) (hτ : 0 < τ) (Y : j.Point) {G : j.Tracks → ℝ}
    (hg : ∀ x, 0 ≤ G x) : 0 ≤ j.flux e Y G :=
  Finset.expect_nonneg fun x _ ↦ mul_nonneg (div_nonneg (h.row_pos hτ ..).le (h.1.pos _).le)
    (hg x)

theorem flux_mul {ι κ : Type} (j : PathGrid b τ) (e : ℝ) (Y : j.Point)
    (I : Finset ι) (J : Finset κ) (G : ι → j.Tracks → ℝ) (H : κ → j.Tracks → ℝ) :
    j.flux e Y (fun x ↦ (∑ i ∈ I, G i x) * ∑ k ∈ J, H k x) =
      ∑ i ∈ I, ∑ k ∈ J, j.flux e Y (fun x ↦ G i x * H k x) := by
  simp_rw [sum_mul_sum,flux_cross]

end PathGrid

end CoulombBEC
