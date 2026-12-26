module

public import CoulombBEC.Definitions

/-!
# Removing the kinetic weight at the origin

All bounds on sums are over arbitrary finite sets. In particular, no convergence
of a signed infinite series is inferred from a bound on its total alone.
-/

@[expose] public section
noncomputable section

open Filter Finset

namespace CoulombBEC

variable {ι : Type*} {n b t : ι → ℝ} {u V d N q B X Y K : ℝ}

/-- In the upper region the inverse cost is at most 1/u even in an arbitrarily
large box. The lower region has to be estimated separately. -/
theorem remove_weight (hn : ∀ i, 0 ≤ n i) (hb : ∀ i, 0 ≤ b i)
    (ht : ∀ i, 0 ≤ t i) (hu : 0 < u)
    (hX : Low t n u X) (hY : Low t b u Y)
    (hK : ∀ s : Finset ι, ∑ i ∈ s, t i * |n i - b i| ≤ K)
    (s : Finset ι) :
    ∑ i ∈ s, |n i - b i| ≤ X + Y + K / u := by
  classical
  let A := s.filter fun i ↦ t i < u
  have hA : ∀ i ∈ A, t i < u := fun _ hi ↦ (mem_filter.mp hi).2
  have hlow : ∑ i ∈ A, (n i + b i) ≤ X + Y := by
    rw [sum_add_distrib]
    exact add_le_add (hX A hA) (hY A hA)
  calc
    _ ≤ ∑ i ∈ s, ((if t i < u then n i + b i else 0) +
          t i * |n i - b i| / u) := by
      refine sum_le_sum fun i _ ↦ ?_
      split_ifs with h
      · exact le_add_of_le_of_nonneg
          ((abs_sub _ _).trans (by rw [abs_of_nonneg (hn i), abs_of_nonneg (hb i)]))
          (div_nonneg (mul_nonneg (ht i) (abs_nonneg _)) hu.le)
      · rw [zero_add, le_div_iff₀ hu, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_div]
      exact add_le_add hlow (div_le_div_of_nonneg_right (hK s) hu.le)

/-- The numerator is the number outside zero, and the reference is the
finite-box sum divided by volume. No lower bound for the momentum mesh occurs. -/
theorem infrared_depletion (hn : ∀ i, 0 ≤ n i) (hb : ∀ i, 0 ≤ b i)
    (ht : ∀ i, 0 ≤ t i) (hu : 0 < u) (hV : 0 < V) (hN : N = d * V)
    (hnum : HasSum n (N * (1 - q))) (href : HasSum b (V * B))
    (hX : Low t n u (V * X)) (hY : Low t b u (V * Y))
    (hK : ∀ s : Finset ι, ∑ i ∈ s, t i * |n i - b i| ≤ V * K) :
    |d * (1 - q) - B| ≤ X + Y + K / u ∧
    (∀ s : Finset ι, ∑ i ∈ s, (1 + t i) * |n i - b i| ≤
      V * (X + Y + K / u + K)) := by
  have h := remove_weight hn hb ht hu hX hY hK
  constructor
  · have hlim : |N * (1 - q) - V * B| ≤ V * X + V * Y + V * K / u :=
      le_of_tendsto (hnum.sub href).abs <| Eventually.of_forall fun s ↦
        (abs_sum_le_sum_abs _ _).trans (h s)
    rw [hN, mul_right_comm d V, mul_comm _ V, ← mul_sub, abs_mul, abs_of_pos hV,
        ← mul_add, mul_div_assoc, ← mul_add] at hlim
    exact (mul_le_mul_iff_right₀ hV).mp hlim
  · intro s
    simp only [add_mul, one_mul, sum_add_distrib]
    exact (add_le_add (h s) (hK s)).trans_eq (by ring)

end CoulombBEC
