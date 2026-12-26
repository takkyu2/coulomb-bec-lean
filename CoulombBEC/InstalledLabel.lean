module

public import CoulombBEC.FrozenLabel

/-!
# A newly sampled coordinate contributes only the cost of the prescribed orbital
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {i j : Fin N} {W : Torus N → ℝ} {F : FieldFn N}
variable {c : ℝ} {u : Site → ℂ}

def atLabel (i : Fin N) (u : Site → ℂ) : FieldFn N := fun X ↦ u (site X i)

structure SiteTrial (ℓ c : ℝ) (u : Site → ℂ) : Prop where
  cont : Continuous u
  mass : (∫ z, ‖u z‖^2) = 1
  smooth {m : ℕ} (i : Fin m) : BoxSmooth ℓ (atLabel i u)
  cost {m : ℕ} (i : Fin m) (X : Torus m) :
    replaceAvg i (dirDensity ℓ (atLabel i u)) X ≤ c

def install (i : Fin N) (z : Site) (u : Site → ℂ) (F : FieldFn N) :=
  atLabel i u * freezeAt i z F

theorem atLabel_other (ℓ : ℝ) (a : Axis N) (hi : i ≠ a.1) (u : Site → ℂ) (X : Torus N) :
    axisD ℓ a (atLabel i u) X = 0 := by
  simp [axisD,atLabel,disp_other _ _ _ hi]

theorem SiteTrial.install_smooth (h : SiteTrial ℓ c u) (hl : 0 < ℓ) (hf : BoxSmooth ℓ F)
    (i : Fin N) (z : Site) : BoxSmooth ℓ (install i z u F) :=
  (h.smooth i).mul (hf.freeze hl i z)

theorem SiteTrial.mass_avg (h : SiteTrial ℓ c u) (i : Fin N) (X : Torus N) :
    replaceAvg i (fun Y ↦ ‖atLabel i u Y‖^2) X = 1 := by
  simp only [replaceAvg,atLabel,site_replace,h.mass]

theorem SiteTrial.dir_install (h : SiteTrial ℓ c u) (hl : 0 < ℓ) (hf : BoxSmooth ℓ F)
    (i : Fin N) (z : Site) (X : Torus N) :
    dirDensity ℓ (install i z u F) X ≤ dirDensity ℓ (atLabel i u) X * ‖F (replace X i z)‖^2 +
      ‖atLabel i u X‖^2 * dirDensity ℓ F (replace X i z) := by
  simp only [dirDensity,sum_mul,mul_sum,← sum_add_distrib,install,
    (h.smooth i).d_mul (hf.freeze hl i z) hl,Pi.mul_apply,Pi.add_apply,freeze_partial]
  refine sum_le_sum fun a _ ↦ ?_
  by_cases hi : i = a.1
  · rw [ite_eq_left hi,mul_zero,add_zero,norm_mul,mul_pow]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hi,atLabel_other _ _ hi,zero_mul,zero_add,norm_mul,mul_pow]
  exact le_add_of_nonneg_left (by positivity)

theorem norm_install (i : Fin N) (z : Site) (u : Site → ℂ) (F : FieldFn N) (X : Torus N) :
    ‖install i z u F X‖^2 = ‖atLabel i u X‖^2 * ‖F (replace X i z)‖^2 := by
  rw [install,Pi.mul_apply,norm_mul,mul_pow]
  rfl

end CoulombBEC
