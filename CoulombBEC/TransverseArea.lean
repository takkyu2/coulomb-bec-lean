module

public import CoulombBEC.PowerTails
public import CoulombBEC.TileDisplacement

/-!
# Counting arbitrary injective images on a two-dimensional periodic grid
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {n : ℕ}

def reach (a b : Floor n) := max (axisGap (a 0) (b 0)) (axisGap (a 1) (b 1))
def fall (a b : Floor n) := decay 2 (reach a b)

theorem fall_pos (a b : Floor n) : 0 < fall a b := decay.pos _ (Nat.cast_nonneg _)
theorem fall_le (a b : Floor n) : fall a b ≤ 1 := decay.le_one _ (Nat.cast_nonneg _)

theorem fall_symm (a b : Floor n) : fall a b = fall b a := by
  rw [fall,fall,reach,reach,axisGap.symm (a 0),axisGap.symm (a 1)]

variable {Ω : Type} [NeZero n] {r : Ω → Floor n} {S : Finset Ω} {a : Floor n} {R : ℕ}

theorem area_cell (hr : Function.Injective r) (h : ∀ u ∈ S, reach a (r u) ≤ R) :
    S.card ≤ (2*R+1)^2 := by
  let f := fun u ↦ (r u 0, r u 1)
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    apply hr
    funext i
    fin_cases i
    · exact h₁
    · exact h₂
  have hs : S.image f ⊆ Roof.hood (a 0) R ×ˢ Roof.hood (a 1) R := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (h u hu)
    exact mem_product.mpr ⟨Roof.in_hood.mpr (axisGap.near_iff.mpr h₁),
      Roof.in_hood.mpr (axisGap.near_iff.mpr h₂)⟩
  rw [← card_image_of_injective S hf,sq]
  apply (card_le_card hs).trans
  rw [card_product]
  exact Nat.mul_le_mul (Roof.hood_size _ _) (Roof.hood_size _ _)

omit [NeZero n] in
theorem area_mass (h : ∀ u ∈ S, R ≤ reach a (r u)) :
    (∑ u ∈ S, fall a (r u)) ≤ (S.card:ℝ) * decay 2 R := by
  apply (sum_le_sum (s:=S) (fun u hu ↦ decay.mono 2 (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (h u hu)))).trans_eq
  rw [sum_const,nsmul_eq_mul]

end Sway

end CoulombBEC
