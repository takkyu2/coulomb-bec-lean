module

public import CoulombBEC.CloudChart

/-!
# Summable envelopes for successive neutral differences of the periodic potential
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ℓ A R : ℝ} {n : ℕ} {U V : Site → ℝ}

def spaceStep (y : Site) (U : Site → ℝ) (x : Site) := U (x+y) - U x

def CloudBand (ℓ R : ℝ) (n : ℕ) (A : ℝ) (U : Site → ℝ) : Prop :=
  0 ≤ A ∧ ∃ u : Wave → ℂ,
    (∀ x, HasSum (fun p ↦ u p * waveFn p x) (U x:ℂ)) ∧
    ∀ p, ‖u p‖ ≤ A * (radius ℓ p ^ n * |cloudSymbol ℓ R p|)

theorem cloudAt_band (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2) :
    CloudBand b.side R 0 1 (cloudAt b.side R) := by
  refine ⟨zero_le_one,fun p ↦ (cloudSymbol b.side R p:ℂ),fun x ↦ ?_,fun p ↦ ?_⟩
  · rw [show (cloudAt b.side R x:ℂ) = _ from congrFun (cloudAt_fourier hl hr hs) x]
    exact siteSeries_sum (cloud_rapid b.side_pos hr).sum x
  simp

theorem wave_chord (hl : 0 < ℓ) (z : Site) (p : Wave) :
    ‖waveFn p z - 1‖ ≤ siteRadius ℓ z * radius ℓ p := by
  have he := shiftBy_chord ℓ (siteLift ℓ z) p
  rw [lift_shift hl,lift_norm hl,energy,← mul_pow] at he
  exact le_of_sq_le_sq he (mul_nonneg (radius_nn hl _) (radius_nonneg _ _))

namespace CloudBand
variable (h : CloudBand ℓ R n A U)
include h

theorem diff (hl : 0 < ℓ) (y : Site) :
    CloudBand ℓ R (n+1) (A * siteRadius ℓ y) (spaceStep y U) := by
  obtain ⟨ha,u,hu,hb⟩ := h
  refine ⟨mul_nonneg ha (radius_nn hl _),fun p ↦ u p * (waveFn p y - 1),
    fun x ↦ ?_,fun p ↦ ?_⟩
  · rw [spaceStep,Complex.ofReal_sub]
    exact ((hu (x+y)).sub (hu x)).congr_fun fun p ↦ by rw [wave_translate]; ring
  rw [norm_mul]
  exact (mul_le_mul (hb p) (wave_chord hl y p) (norm_nonneg _)
    ((norm_nonneg _).trans (hb p))).trans_eq (by ring)

theorem bound (hl : 0 < ℓ) (hr : 0 < R) (x : Site) :
    |U x| ≤ A * (cloudConstant n / R^(n+1)) := by
  obtain ⟨ha,u,hu,hb⟩ := h
  have ht := (cloud_moment_sum hl hr n).mul_left A
  have he (p) : ‖u p * waveFn p x‖ ≤ A * (radius ℓ p ^ n * |cloudSymbol ℓ R p|) := by
    rw [norm_mul,wave_norm,mul_one]
    exact hb p
  have hs := ht.of_nonneg_of_le (fun _ ↦ norm_nonneg _) he
  rw [← Real.norm_eq_abs,← Complex.norm_real,← (hu x).tsum_eq]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum he ht).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (cloud_moment hl hr n) ha

end CloudBand

end CoulombBEC
