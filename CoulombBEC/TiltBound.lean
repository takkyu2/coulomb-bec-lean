module

public import CoulombBEC.Quotient

/-!
# A complex denominator for the quadratic quotient and uniform estimates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {L : ShiftLine N} {F G H U : FieldFn N}
    {A B : ℝ → FieldFn N}

structure Transverse (F G : FieldFn N) : Prop where
  f : MemLp F 2 volume
  g : MemLp G 2 volume
  nz : ∀ᵐ X, F X ≠ 0
  re : ∀ᵐ X, conj (F X) = F X
  im : ∀ᵐ X, conj (G X) = -G X

theorem Transverse.major (h : Transverse F G) (t : ℝ) :
    ∀ᵐ X, ‖F X‖ ≤ ‖tilt F G t X‖ ∧ |t| * ‖G X‖ ≤ ‖tilt F G t X‖ ∧ tilt F G t X ≠ 0 := by
  filter_upwards [h.nz,h.re,h.im] with X hn hr hi
  have hx : ‖tilt F G t X‖^2 = ‖F X‖^2 + t^2 * ‖G X‖^2 := tilt_size hr hi t
  have ht := norm_pos_iff.mpr hn
  have hu : ‖F X‖ ≤ ‖tilt F G t X‖ := by
    nlinarith only [hx,norm_nonneg (tilt F G t X),ht,sq_nonneg (t*‖G X‖)]
  refine ⟨hu,?_,norm_pos_iff.mp (ht.trans_le hu)⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,sq_abs,hx]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem Transverse.quot (h : Transverse F G) {t : ℝ} (ht : 0 < t) :
    Essential (quotientField F G t) t⁻¹ ∧
      ∀ᵐ X, quotientField F G t X * tilt F G t X = G X := by
  have hm : AEStronglyMeasurable (tilt F G t) volume :=
    (h.f.add (h.g.const_mul (t:ℂ))).aestronglyMeasurable
  refine ⟨⟨h.g.aestronglyMeasurable.div₀ hm,?_⟩,?_⟩
  · filter_upwards [h.major t] with X hx
    have he := hx.2.1
    rw [abs_of_pos ht] at he
    rw [quotientField,norm_div,div_le_iff₀ (norm_pos_iff.mpr hx.2.2),inv_mul_eq_div,
      le_div_iff₀' ht]
    exact he
  · filter_upwards [h.major t] with X hx
    exact div_mul_cancel₀ _ hx.2.2

theorem Transverse.dominate (h : Transverse F G) (t : ℝ) :
    ∀ᵐ X, ‖quotientField F G t X‖ ≤ ‖G X / F X‖ ∧ ‖quotientField F G t X * t‖ ≤ 1 := by
  filter_upwards [h.major t,h.nz] with X hx hn
  simp only [quotientField,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine ⟨div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hn) hx.1,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr hx.2.2),one_mul,mul_comm]
  exact hx.2.1

theorem Transverse.cont (h : Transverse F G) :
    ∀ᵐ X, Tendsto (fun t ↦ quotientField F G t X) (𝓝[>] 0) (𝓝 (G X / F X)) := by
  filter_upwards [h.nz] with X hn
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun t ↦ tilt F G t X) (𝓝[>] 0) (𝓝 (F X)) := by
    simpa [tilt] using (ht.ofReal.mul_const (G X)).const_add (F X)
  exact tendsto_const_nhds.div hh hn

end CoulombBEC
