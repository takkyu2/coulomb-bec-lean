module

public import CoulombBEC.EffectiveSeparation

/-!
# Controlling the price of the artificial endpoint correction
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Curve

variable {b : Box} {D : ℝ} {m : ℕ} (P Q : Curve b D m)

theorem score_bound : P.score Q ≤ 9 * decay 1 (P.endGap Q) +
    ∑ i ∈ range (m+2), decay 2 (P.gap Q i) := by
  let w := fun x i ↦ decay 2 (P.endGap Q + Nat.dist x i)
  have hn (x i : ℕ) : 0 ≤ w x i :=
    (decay.pos _ (add_nonneg (P.endGap_nn Q) (Nat.cast_nonneg _))).le
  have sum_w (x : ℕ) : (∑ i ∈ range (m+2), w x i) ≤ 4 * decay 1 (P.endGap Q) :=
    decay.row (l:=id) (s:=range (m+2)) Function.injective_id.injOn le_rfl (P.endGap_nn Q) x
  have hw (i : ℕ) (hi : i ∈ range (m+2)) :
      decay 2 (P.sep Q i) ≤ decay 2 (P.gap Q i) + (w 0 i + w (m+1) i) := by
    have hm : rim m i = Nat.dist 0 i ∨ rim m i = Nat.dist (m+1) i := by
      simp only [mem_range] at hi
      unfold rim Nat.dist
      omega
    rcases min_choice (P.gap Q i) (P.endGap Q + (rim m i:ℝ)) with h|h
    · rw [sep,h]
      exact le_add_of_nonneg_right (add_nonneg (hn _ _) (hn _ _))
    refine le_add_of_nonneg_of_le (decay.pos _ (P.gap_nn Q i)).le ?_
    rw [sep,h]
    rcases hm with hm|hm
    · rw [hm]
      exact le_add_of_nonneg_right (hn _ _)
    rw [hm]
    exact le_add_of_nonneg_left (hn _ _)
  have ht := sum_le_sum hw
  rw [sum_add_distrib,sum_add_distrib] at ht
  unfold score
  linarith only [ht,sum_w 0,sum_w (m+1)]

theorem score_cover {α : Type} {s : Finset α} {l : α → ℕ}
    (hl : Set.InjOn l ↑s) (hs : ∀ i ∈ s, l i ≤ m+1) :
    (∑ i ∈ s, decay 2 (P.sep Q (l i))) ≤ P.score Q := by
  refine le_trans ?_ (le_add_of_nonneg_left (decay.pos _ (P.endGap_nn Q)).le)
  refine sum_le_sum_of_injOn l hl ?_ (fun _ _ ↦ le_rfl)
    (fun _ _ _ ↦ (decay.pos _ (P.sep_nn Q _)).le)
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.lt_succ_of_le (hs a ha))

end Curve

end CoulombBEC
