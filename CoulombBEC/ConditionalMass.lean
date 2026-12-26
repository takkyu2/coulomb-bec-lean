module

public import CoulombBEC.ResamplingKernel

/-!
# Mass recovery for a change of conditional law with explicit support
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {L : Finset I} {D P W : (I → A) → ℝ}

theorem avg_positive_at {Ω : Type} [Fintype Ω] {f : Ω → ℝ} {x : Ω}
    (hf : ∀ y, 0 ≤ f y) (hx : 0 < f x) : 0 < 𝔼 y, f y := by
  have : Nonempty Ω := ⟨x⟩
  rw [expect_eq_sum_div_card]
  exact div_pos (sum_pos' (fun y _ ↦ hf y) ⟨x,mem_univ _,hx⟩)
    (Nat.cast_pos.mpr Fintype.card_pos)

omit [Nonempty A] in
theorem insert_fixed (L : Finset I) (P D W : (I → A) → ℝ) (x y : I → A) :
    insertLaw L P D (patch L x y) W = insertLaw L P D x W := by
  simp only [insertLaw,redraw,patch_absorb (subset_refl _)]

omit [Nonempty A] in
theorem redraw_positive (hd : ∀ x, 0 ≤ D x) {x y : I → A}
    (hy : 0 < D y) (he : ∀ i ∉ L, y i = x i) : 0 < redraw L D x := by
  have ha : patch L x y = y := by
    funext i
    by_cases hi : i ∈ L
    · rw [patch_in hi]
    rw [patch_out hi,he i hi]
  exact avg_positive_at (f:=fun z ↦ D (patch L x z)) (x:=y)
    (fun _ ↦ hd _) (by rw [ha]; exact hy)

theorem insert_mass (hd : ∀ x, 0 ≤ D x)
    (hs : ∀ y, P y ≠ 0 → W y ≠ 0 → ∃ z, 0 < D z ∧ ∀ i ∉ L, z i = y i) :
    (𝔼 x, D x * insertLaw L P D x W) = 𝔼 y, W y * P y := by
  rw [avg_redraw L,avg_redraw L (fun y ↦ W y * P y)]
  refine expect_congr rfl fun x _ ↦ ?_
  have he : redraw L (fun x ↦ D x * insertLaw L P D x W) x = redraw L D x * insertLaw L P D x W := by
    simp only [redraw,insert_fixed,← expect_mul]
  rw [he,insertLaw]
  by_cases hx : redraw L D x = 0
  · rw [hx,zero_mul]
    have hz (y : I → A) : W (patch L x y) * P (patch L x y) = 0 := by
      by_contra hn
      obtain ⟨z,hz,h⟩ := hs _ (right_ne_zero_of_mul hn) (left_ne_zero_of_mul hn)
      exact (redraw_positive hd hz (L:=L) (x:=x) (fun i hi ↦ (h i hi).trans
        (patch_out hi _ _))).ne' hx
    simp only [redraw,hz]
    simp
  exact mul_div_cancel₀ _ hx

end CoulombBEC
