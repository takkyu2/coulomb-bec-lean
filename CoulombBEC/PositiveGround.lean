module

public import CoulombBEC.Orientation

/-!
# Canonical choice of sign and a pointwise nonnegative representative
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {f : Amp b.N} {F : FieldFn b.N}

theorem Ground.flip (h : Ground b f) : Ground b (-f) := by
  rw [← neg_one_smul ℝ f]
  refine ⟨h.1.scalar _,h.2.1.scalar _,by rw [mass_scale,h.2.2.1];norm_num,?_⟩
  simpa only [form_scale,neg_sq,one_pow,one_mul] using h.2.2.2

theorem Ground.oriented (h : Ground b f) (hf : RealWave F f) (hp : 0 < f 0) :
    ∀ᵐ X, 0 < (F X).re := by
  apply h.bottom.positive (h.bottom.components (h.position_min hf)).1
  intro hn
  have hm := integral_nonpos_of_ae hn
  have hi := integral_re (hf.lp.integrable (by norm_num))
  change (∫ X, (F X).re) = (∫ X, F X).re at hi
  rw [← fc_zero,hf.formula,Complex.ofReal_re] at hi
  exact hp.not_ge (hi ▸ hm)

theorem oriented_ground (b : Box) :
    ∃ (f : Amp b.N) (A : Torus b.N → ℝ), Ground b f ∧ 0 < f 0 ∧ RealWave (liftR A) f ∧
      (∀ X, 0 ≤ A X) ∧ ∀ᵐ X, 0 < A X := by
  obtain ⟨f,h,hp⟩ : ∃ f, Ground b f ∧ 0 < f 0 := by
    obtain ⟨g,hg⟩ := ground_exists b
    rcases lt_or_gt_of_ne hg.vacuum with hx|hx
    · exact ⟨-g,hg.flip,neg_pos.mpr hx⟩
    · exact ⟨g,hg,hx⟩
  obtain ⟨A,ha⟩ := h.1.real_wave
  refine ⟨f,fun X ↦ ‖A X‖,h,hp,⟨ha.lp.norm.ofReal,?_⟩,fun X ↦ norm_nonneg _,
    (h.nonvanishing ha).mono (fun X hx ↦ norm_pos_iff.mpr hx)⟩
  have he : liftR (fun X ↦ ‖A X‖) =ᵐ[volume] A := by
    filter_upwards [h.oriented ha hp,h.real_position ha] with X hx hr
    have hc := Complex.conj_eq_iff_re.mp hr
    change (‖A X‖:ℂ) = A X
    rw [← hc,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  intro k
  rw [fc_congr he,ha.formula]

end CoulombBEC
