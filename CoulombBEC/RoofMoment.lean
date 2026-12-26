module

public import CoulombBEC.CoveringRegion
public import CoulombBEC.AssessPairs
public import CoulombBEC.TransferBill

/-!
# Combining subset moments with a deterministic bound on the number of labels
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable {X : Type} [Fintype X] {R : Family N A → Prop} {u : A → ℝ}
    {S : A → Prop} {U M : ℝ}

theorem Cover.weighted (h : Cover R u S U M) (hu : ∀ x, 0 ≤ u x)
    {r : X → ℝ} (hr : ∀ x, 0 ≤ r x) (ζ : X → Fin N → ℝ)
    {a : Twins N A} {d : Tags N A} (hd : ∀ Y i, 0 ≤ d Y i) (Y : Family N A) (hy : R Y)
    (ha : ∀ k i, a Y k i = assess r (fun x ↦ ζ x k * ζ x i))
    (ht : ∀ t : Finset (Fin N), assess r (fun x ↦ (∑ i ∈ t, ζ x i)^2) ≤
      (t.card:ℝ)*(8 + 2*∑ i ∈ t,d Y i)) :
    table u a Y ≤ M * (8*(U/N) + 2*tab (roof S U) d Y) := by
  let s := inside S Y
  have hz (i : Fin N) (hi : i ∉ s) : u (Y i) = 0 := by
    apply le_antisymm _ (hu _)
    have hn : ¬S (Y i) := fun h' ↦ hi ((inside_iff ..).mpr h')
    exact (h.below _).trans_eq (by rw [roof,flag_no hn,mul_zero])
  have hb (t : Finset (Fin N)) (hs : t ⊆ s) :
      assess r (fun x ↦ (∑ i ∈ t, ζ x i)^2) ≤ (s.card:ℝ)*(8 + 2*∑ i ∈ s,d Y i) := by
    apply (ht t).trans
    have hp := sum_nonneg (s:=t) fun i _ ↦ hd Y i
    exact mul_le_mul (Nat.cast_le.mpr (card_le_card hs)) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs fun i _ _ ↦ hd Y i)
        zero_le_two)) (by positivity) (by positivity)
  have hh := weighted_short hr ζ s (fun i ↦ hu (Y i)) (fun i ↦
    (h.below (Y i)).trans (roof_le _ h.positive _)) hz hb
  apply (table_le hr ζ u a Y ha).trans
  apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh
    (by positivity : 0 ≤ (N:ℝ))) (by positivity : 0 ≤ (N:ℝ))).trans
  have he : 0 ≤ 8*(U/N) + 2*tab (roof S U) d Y := add_nonneg
    (mul_nonneg (by norm_num) (div_nonneg h.positive (by positivity)))
    (mul_nonneg zero_le_two (tab_nn (roof_nn S h.positive) hd Y))
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.bound Y hy) he)
  rw [roof_crowd,roof_tab]
  dsimp only [s]
  exact le_of_eq (by ring)

end Turn

end CoulombBEC
