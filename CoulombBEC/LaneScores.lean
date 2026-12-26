module

public import CoulombBEC.AnchorScores
public import CoulombBEC.DriftReversal

/-!
# Uniform integrability and vanishing mean of the total transverse score
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {n m k : ℕ} [NeZero n]

theorem mean_over {Ω ι : Type} [Fintype Ω] (s : Finset ι) (f : Ω → ι → ℝ) :
    (𝔼 p, ∑ i ∈ s, f p i) = ∑ i ∈ s, 𝔼 p, f p i := by
  simp only [expect_eq_sum_div_card,← sum_div]
  rw [sum_comm]

theorem down_sum (k m : ℕ) : (∑ i ∈ range (m+2), down k (time m i)) ≤ envelope k := by
  have hh (i : ℕ) : down k (time m i) ≤ down k i + down k (m+1-i) := by
    unfold time
    rcases min_choice i (m+1-i) with h|h
    · rw [h]
      exact le_add_of_nonneg_right (down_nn ..)
    rw [h]
    exact le_add_of_nonneg_left (down_nn ..)
  apply (sum_le_sum (fun i _ ↦ hh i)).trans
  rw [sum_add_distrib,show (∑ i ∈ range (m+2), down k (m+1-i)) =
    ∑ i ∈ range (m+2), down k i from sum_range_reflect (down k) (m+2),← two_mul]
  exact mul_le_mul_of_nonneg_left ((down_series k).sum_le_tsum _ fun i _ ↦ down_nn k i) zero_le_two

namespace Frame

variable (P : Frame n m k)

def exposure (L : Lane n m) (p : Pick m k) :=
  ∑ i ∈ range (m+2), fall (L.trace i) ((P.lane p).trace i)

theorem mean_exposure (L : Lane n m) : (𝔼 p, P.exposure L p) ≤ envelope k := by
  unfold exposure
  rw [mean_over]
  exact (sum_le_sum fun _ _ ↦ P.probe_mean _).trans (down_sum k m)

theorem exp_exposure (L : Lane n m) :
    (𝔼 p, exp (charge/2 * P.exposure L p)) ≤ 2 := by
  rw [avg_pair]
  simp only [exposure,lane]
  exact expect_le univ_nonempty fun z _ ↦ return_exp L.trace (P.guide z)
    (P.size.trans (Nat.div_le_self ..))

end Frame

end Sway

end CoulombBEC
