module

public import CoulombBEC.PairIsolation

/-!
# The cutoff eliminates third contacts at either end of the pair
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}

namespace Isolated

variable (h : Isolated ℓ σ i j X)
include h

theorem pos : 0 < sep ℓ i j X := h.hs.trans_le h.lower

theorem total :
    100000000 * (sep ℓ i j X^4 * ∑ k ∈ spectators i j, repel ℓ σ i k X) ≤ 1 := by
  rw [← isolation_value h.hl h.upper]
  exact h.active

theorem distant (hk : k ∈ spectators i j) : 32 * sep ℓ i j X ≤ sep ℓ i k X := by
  have hh := single_le_sum (f := fun k ↦ repel ℓ σ i k X)
    (fun k _ ↦ by unfold repel; positivity) hk
  have hr := h.pos
  have hs := h.hs
  have hw := h.lower
  have hc := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (pow_nonneg hr.le 4)) (by norm_num : (0:ℝ) ≤ 100000000)).trans h.total
  have hp := safeSq_pos h.hl hs i k X
  rw [repel,inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hc
  have he : 10000 * sep ℓ i j X ^ 2 ≤ safeSq ℓ σ i k X := by
    apply le_of_sq_le_sq _ hp.le
    convert hc using 1
    ring
  apply le_of_sq_le_sq _ (sep_nn h.hl _ _ _)
  nlinarith [pow_le_pow_left₀ hs.le hw 2, (safeSq_bounds ℓ σ i k X).2,
    (flat_compare h.hl i k X).2]

theorem distant' (hk : k ∈ spectators i j) : 31 * sep ℓ i j X ≤ sep ℓ j k X := by
  linarith [h.distant hk,sep_triangle h.hl i k j X,sep_swap ℓ k j X]

theorem off_core (hk : k ∈ spectators i j) : 4 * σ < sep ℓ i k X := by
  linarith [h.distant hk,h.hs,h.lower]

theorem sum_ratios :
    ∑ k ∈ spectators i j, (sep ℓ i j X / sep ℓ i k X)^4 ≤ 1 := by
  refine le_trans ?_ h.total
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro k hk
  have hp := safeSq_pos h.hl h.hs i k X
  have h₁ := h.off_core hk
  have hrs : 0 < sep ℓ i k X := by linarith [h.hs]
  have hs := safeSq_off h.hs (i := i) (k := k) (X := X)
    (by nlinarith [h.hs,(flat_compare h.hl i k X).1])
  have hb := (le_of_eq hs).trans (flat_compare h.hl i k X).2
  rw [repel,inv_pow,← mul_assoc,← div_eq_mul_inv,div_pow,div_le_div_iff₀
    (by positivity) (by positivity),mul_assoc, mul_comm (100000000:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [pow_le_pow_left₀ hp.le hb 2,show 0 ≤ sep ℓ i k X ^ 4 by positivity]

theorem unique (h' : Isolated ℓ σ i k X) : j = k := by
  by_contra hne
  have hk := h.distant (mem_spectators.mpr ⟨Ne.symm hne,h'.ne.symm⟩)
  have hj := h'.distant (mem_spectators.mpr ⟨hne,h.ne.symm⟩)
  linarith [h.pos]

end Isolated

end CoulombBEC
