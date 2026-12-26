module

public import CoulombBEC.LocalPartition

/-!
# Positive quadrature with a common modulus of continuity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {W : J → Site → ℝ}

def sampleSum (a : J → Site) (μ : J → ℝ) (g : Site → ℝ) := ∑ y, μ y * g (a y)

structure SiteRule (b : Box) (δ : ℝ) (a : J → Site) (μ : J → ℝ) : Prop where
  pos : ∀ y, 0 < μ y
  mass : ∑ y, μ y = b.volume
  error : ∀ {g : Site → ℝ} {ε : ℝ}, Continuous g → 0 < ε →
    (∀ x z, dist x z < δ → |g z - g x| ≤ ε) →
    |sampleSum a μ g - b.volume * ∫ x, g x| ≤ b.volume * ε

namespace SiteCover
variable (h : SiteCover δ a W)
include h

theorem estimate {g : Site → ℝ} (hg : Continuous g) (_he : 0 < ε)
    (ho : ∀ x z, dist x z < δ → |g z - g x| ≤ ε) :
    |(∑ y, (∫ x, W y x) * g (a y)) - ∫ x, g x| ≤ ε := by
  let r (y : J) (x : Site) := W y x * (g (a y) - g x)
  have hr (y : J) : Continuous (r y) := (h.cont y).mul (continuous_const.sub hg)
  have heq : (∑ y, (∫ x, W y x) * g (a y)) - ∫ x, g x =
      ∫ x, ∑ y, r y x := by
    simp only [r,mul_sub,sum_sub_distrib,← sum_mul,h.total,one_mul]
    rw [integral_sub (integrable_finsetSum _ (fun y _ ↦ (cont_int (h.cont y)).mul_const _))
      (cont_int hg),integral_finsetSum _ (fun y _ ↦ (cont_int (h.cont y)).mul_const _)]
    simp only [integral_mul_const]
  rw [heq]
  refine abs_integral_le_integral_abs.trans ?_
  have hc : Continuous (fun x ↦ |∑ y, r y x|) := (continuous_finsetSum _ (fun y _ ↦ hr y)).abs
  refine (integral_mono (cont_int hc) (integrable_const ε) ?_).trans (by simp)
  intro x
  change |∑ y, r y x| ≤ ε
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, W y x * ε := by
      refine sum_le_sum fun y _ ↦ ?_
      by_cases hz : W y x = 0
      · simp [r,hz]
      simp only [r,abs_mul,abs_of_nonneg (h.nn _ _)]
      exact mul_le_mul_of_nonneg_left (ho x _ (h.near y x hz)) (h.nn _ _)
    _ = ε := by rw [← sum_mul,h.total,one_mul]

theorem rule (b : Box) :
    SiteRule b δ a (fun y ↦ b.volume * ∫ x, W y x) where
  pos y := mul_pos b.vol_pos (integral_pos_of_integrable_nonneg_ne_zero (h.cont y)
    (cont_int (h.cont y)) (h.nn y) (h.core y).ne')
  mass := by
    rw [← mul_sum,← integral_finsetSum _ (fun y _ ↦ cont_int (h.cont y))]
    simp [h.total]
  error := by
    intro g ε hg he ho
    simp only [sampleSum,mul_assoc,← mul_sum,← mul_sub,abs_mul,abs_of_pos b.vol_pos]
    exact mul_le_mul_of_nonneg_left (h.estimate hg he ho) b.vol_pos.le

end SiteCover

end CoulombBEC
