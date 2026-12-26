module

public import CoulombBEC.FlatWeights
public import CoulombBEC.WeightComposition

/-!
# A smooth core for the inverse fourth power of distance
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}

def safeSq (ℓ σ : ℝ) (i k : Fin N) :=
  flatSq ℓ i k + σ^2 • ((unitCore : ℝ → ℝ) ∘ ((σ^2)⁻¹ • flatSq ℓ i k))

def repel (ℓ σ : ℝ) (i k : Fin N) (X : Torus N) := (safeSq ℓ σ i k X)⁻¹ ^ 2

theorem safeSq_smooth (hl : 0 < ℓ) (σ : ℝ) (i k : Fin N) :
    BoxSmooth ℓ (safeSq ℓ σ i k) :=
  (flatSq_smooth hl i k).add (((flatSq_smooth hl i k).scale _).compose unitCore.contDiff |>.scale _)

theorem safeSq_bounds (ℓ σ : ℝ) (i k : Fin N) (X : Torus N) :
    flatSq ℓ i k X ≤ safeSq ℓ σ i k X ∧ safeSq ℓ σ i k X ≤ flatSq ℓ i k X + σ^2 := by
  simp only [safeSq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) unitCore.nonneg),
    add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) unitCore.le_one)⟩

theorem safeSq_pos (hl : 0 < ℓ) (hs : 0 < σ) (i k : Fin N) (X : Torus N) :
    0 < safeSq ℓ σ i k X := by
  rcases ((show 0 ≤ sep ℓ i k X^2/16 by positivity).trans (flat_compare hl i k X).1).eq_or_lt with h|h
  · simp only [safeSq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,← h,mul_zero,
      unitCore_flat.flat.eq_of_nhds,zero_add,mul_one]
    positivity
  exact h.trans_le (safeSq_bounds _ _ _ _ _).1

theorem repel_smooth (hl : 0 < ℓ) (hs : 0 < σ) (i k : Fin N) :
    BoxSmooth ℓ (repel ℓ σ i k) :=
  (((safeSq_smooth hl σ i k) : ContDiff ℝ ∞ (safeSq ℓ σ i k ∘ wrap ℓ)).inv
    (fun _ ↦ (safeSq_pos hl hs i k _).ne')).pow 2

theorem safeSq_off (hs : 0 < σ) (hh : σ^2 ≤ flatSq ℓ i k X) :
    safeSq ℓ σ i k X = flatSq ℓ i k X := by
  have he : unitCore ((σ^2)⁻¹ * flatSq ℓ i k X) = 0 :=
    cut_zero (sq_pos_of_pos hs) hh
  simp only [safeSq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,he,mul_zero,add_zero]

def invProfile (s : ℝ) := radQuot (radQuot (cutProfile 16 - cutProfile (1/32))) s

theorem invProfile_regular : CoreRegular invProfile := by
  have h := (cut_flat (by norm_num : (0:ℝ) < 16)).subtract
    (cut_flat (by norm_num : (0:ℝ) < 1/32))
  exact ⟨h.over.over.smooth,h.over.over.compact⟩

theorem invProfile_exact {s : ℝ} (h₁ : 1/32 ≤ s) (h₂ : s ≤ 8) :
    invProfile s = s⁻¹^2 := by
  rw [invProfile,radQuot,radQuot,Pi.sub_apply,
    cut_one (by norm_num : (0:ℝ) < 16) (by linarith) (by linarith),
    cut_zero (by norm_num : (0:ℝ) < 1/32) h₁]
  simp [div_eq_mul_inv,pow_two]

end CoulombBEC
