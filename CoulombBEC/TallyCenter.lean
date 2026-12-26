module

public import CoulombBEC.TallySecond

/-!
# From an uncentered probability weight to a centered complex test
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

variable {K U' : ℝ}

def centered (u : Site → ℝ) := fun z ↦ (u z:ℂ) - 1

structure Weight (ℓ : ℝ) (u : Site → ℝ) (K U : ℝ) : Prop where
  cont : Continuous u
  nn : ∀ z, 0 ≤ u z
  total : (∫ z, u z) = 1
  ceiling : ∀ z, u z ≤ U
  spec : Band ℓ (fun z ↦ (u z:ℂ)) K

theorem centered_cont (h : Continuous u) : Continuous (centered u) :=
  (Complex.continuous_ofReal.comp h).sub continuous_const

theorem centered_coeff (h : Continuous u) (p : Wave) :
    siteCoeff (centered u) p = siteCoeff (fun z ↦ (u z:ℂ)) p - (if p = 0 then 1 else 0) := by
  have hi : Integrable (fun z ↦ waveFn (-p) z * (u z:ℂ)) := ((waveFn (-p)).continuous.mul
    (Complex.continuous_ofReal.comp h)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (waveFn (-p)) := (waveFn (-p)).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  simp only [siteCoeff,centered,mul_sub,mul_one,integral_sub hi hj,wave_integral,neg_eq_zero]

variable {ℓ : ℝ}

theorem Weight.zero (h : Weight ℓ u K U') : siteCoeff (centered u) 0 = 0 := by
  rw [centered_coeff h.cont]
  simp [siteCoeff,integral_complex_ofReal,h.total]

theorem Weight.center_band (h : Weight ℓ u K U') : Band ℓ (centered u) K := by
  intro p
  by_cases hp : p = 0
  · simpa [hp,h.zero] using h.spec 0
  rw [centered_coeff h.cont p,ite_eq_right hp,sub_zero]
  exact h.spec p

theorem Weight.l2 (h : Weight ℓ u K U') : (∫ z, ‖centered u z‖^2) ≤ U' := by
  have he : Integrable u := h.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun z ↦ ‖centered u z‖^2) := ((centered_cont h.cont).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hh : (∫ z, ‖centered u z‖^2) ≤ ∫ z, ((U'-2)*u z+1) := by
    apply integral_mono hg ((he.const_mul _).add (integrable_const _))
    intro z
    have hn := mul_le_mul_of_nonneg_right (h.ceiling z) (h.nn z)
    change ‖centered u z‖^2 ≤ (U'-2)*u z + 1
    rw [centered,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    linarith only [hn]
  rw [integral_add (he.const_mul _) (integrable_const _),integral_const_mul,h.total,
    integral_const,probReal_univ,one_smul] at hh
  linarith only [hh]

end Fluct

end CoulombBEC
