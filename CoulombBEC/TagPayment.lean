module

public import CoulombBEC.ConditionalLabels
public import CoulombBEC.ChangingEndpoints

/-!
# Price of all marked labels in a bounded region at the true landing density
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

open Turn

def fee (M : ℝ) := 1 + 2*entropyPrice*M

theorem fee_pos {M : ℝ} (h : 0 ≤ M) : 0 < fee M := by
  have := entropyPrice_pos
  unfold fee
  positivity

theorem paid_end (hb : ShortBudget j E) (w : j.Vertex → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (𝔼 Y, j.atEnd E Y * tab w (j.tagCost E) Y) ≤
      entropyPrice * τ * (𝔼 x,w x) / b.density := by
  have he : (𝔼 Y, j.atEnd E Y * tab w (j.tagCost E) Y) =
      (𝔼 Y, j.atEnd E Y * ∑ i, w (Y i) * j.charge E j.centeredTag Y i) / b.N := by
    simp only [tab,tagCost,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
      ← mul_div_assoc,← sum_div]
    ring
  rw [he]
  have hn : (0:ℝ) < b.N := Nat.cast_pos.mpr b.particles
  apply (div_le_div_of_nonneg_right (hb.2.2.1 w hw) hn.le).trans_eq
  rw [Box.density,div_div_eq_mul_div]
  ring

theorem tag_paid (hτ : 0 < τ) (ht : τ ≤ 1) (U M : ℝ) :
    ∀ᶠ j in refinements b τ E F, ShortBudget j E →
      ∀ (w : j.Vertex → ℝ), (∀ x, 0 ≤ w x) → (∀ x, w x ≤ U) → (𝔼 x, w x) ≤ M →
        ∀ R : j.Point → Prop, invoice w (Turn.restrict R (j.arrival E)) (j.tagCost E) ≤
          fee M*τ / b.density := by
  have hd := b.density_pos
  filter_upwards [arrival_change hτ ht U (div_pos hτ hd),grid_ready b τ E F]
    with j hj hr hb w hw hs hm R
  have hp (Y : j.Point) := tab_nn hw (d:=j.tagCost E) (fun Z ↦ (hb.2.2.2 Z).2.1) Y
  have he (Y : j.Point) : tab w (j.tagCost E) Y ≤ U := by
    let _ : Nonempty (Fin b.N) := Fin.pos_iff_nonempty.mp b.particles
    exact expect_le univ_nonempty fun i _ ↦
      (mul_le_of_le_one_right (hw _) (tagCost_le hr.1.1 hτ Y i)).trans (hs _)
  have hu := hj _ hp he
  have hx := (paid_end hb w hw).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (mul_pos entropyPrice_pos hτ).le) hd.le)
  apply le_trans _ (hu.trans _)
  · apply expect_le_expect
    intro Y _
    apply mul_le_mul_of_nonneg_right _ (hp Y)
    by_cases hy : R Y
    · simp [Turn.restrict,flag_yes hy]
    simp [Turn.restrict,flag_no hy,sq_nonneg]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx zero_le_two) le_rfl).trans_eq (by
    unfold fee
    ring)

end PathGrid

end CoulombBEC
