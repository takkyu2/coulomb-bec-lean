module

public import CoulombBEC.LabelPath

/-!
# Geometric control of a moving label and its endpoint
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ R ε : ℝ} {i j k l : Fin N} {X : Torus N} {p : Wave}

theorem labelStep_fixed (ℓ : ℝ) (X : Torus N) (hk : i ≠ k) (y : Space) (t : ℝ) :
    site (labelStep ℓ X k y t) i = site X i := by simp [labelStep,hk]

theorem labelStep_at (ℓ : ℝ) (X : Torus N) (k : Fin N) (y : Space) (t : ℝ) :
    site (labelStep ℓ X k y t) k = site X k + shiftBy ℓ (t • y) := by simp [labelStep]

theorem labelStep_target (hl : 0 < ℓ) (X : Torus N) (k l : Fin N) :
    site (labelStep ℓ X k (liftPair ℓ l k X) 1) k = site X l := by
  rw [labelStep_at,one_smul,liftPair,lift_shift hl,relativeSite]
  abel

theorem step_radius (hl : 0 < ℓ) {y : Space} (hy : ‖y‖ < ℓ/2) {t : ℝ}
    (ht : t ∈ Set.Ico (0:ℝ) 1) : siteRadius ℓ (shiftBy ℓ (t • y)) ≤ ‖y‖ := by
  have hm : ‖t • y‖ ≤ ‖y‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  rw [← lift_norm hl,shift_lift_small hl (hm.trans_lt hy)]
  exact hm

theorem sep_labelStep (hl : 0 < ℓ) (X : Torus N) (hk : i ≠ k) {y : Space} (hy : ‖y‖ < ℓ/2)
    {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) :
    sep ℓ i k X ≤ sep ℓ i k (labelStep ℓ X k y t) + ‖y‖ := by
  have he : relativeSite i k X =
      relativeSite i k (labelStep ℓ X k y t) + shiftBy ℓ (t • y) := by
    rw [relativeSite,relativeSite,labelStep_fixed _ _ hk,labelStep_at]
    abel
  rw [sep,he]
  exact (siteRadius_add hl _ _).trans (add_le_add le_rfl (step_radius hl hy ht))

theorem sep_labelStep_fixed (ℓ : ℝ) (X : Torus N) (hi : i ≠ k) (hj : j ≠ k)
    (y : Space) (t : ℝ) :
    sep ℓ i j (labelStep ℓ X k y t) = sep ℓ i j X := by
  simp only [sep,relativeSite,labelStep_fixed _ _ hi,labelStep_fixed _ _ hj]

end CoulombBEC
