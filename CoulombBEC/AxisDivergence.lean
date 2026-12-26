module

public import CoulombBEC.AxisJet
public import CoulombBEC.Expected

/-!
# An integrated divergence inequality for arbitrary form-domain tests
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {a : Axis N} {U V F P : FieldFn N}

theorem AxisJet.commutator (h : AxisJet ℓ a U V) (hf : Derivative (axisLine ℓ a) F P) :
    wavePair F (fun X ↦ V X * F X) = wavePair P (fun X ↦ U X * F X) -
      wavePair F (fun X ↦ U X * P X) := by
  obtain ⟨_,hu⟩ := h.ess
  obtain ⟨C,hc⟩ := h.smooth
  have hv : Essential V C := ⟨h.slope,ae_of_all _ hc⟩
  rw [hf.ibp (h.product hf)]
  unfold wavePair
  simp only [mul_add]
  rw [integral_add (f := fun X ↦ conj (F X)*(U X*P X)) (g := fun X ↦ conj (F X)*(V X*F X))
    ((conjugate_lp hf.1).integrable_mul (hu.lp hf.2.lim))
    ((conjugate_lp hf.1).integrable_mul (hv.lp hf.1)),add_sub_cancel_left]

structure ScalarJet (ℓ : ℝ) (a : Axis N) (u v : Torus N → ℝ) : Prop where
  meas : Measurable u
  slope : Measurable v
  bounded : ∃ C : ℝ, ∀ X, ‖u X‖ ≤ C
  smooth : ∃ C : ℝ, ∀ X, ‖v X‖ ≤ C
  diff : ∀ X t, HasDerivAt (fun s ↦ u (X + displacement ℓ s a))
    (v (X + displacement ℓ t a)) t

variable {u v : Torus N → ℝ}

theorem ScalarJet.complex (h : ScalarJet ℓ a u v) :
    AxisJet ℓ a (fun X ↦ u X) (fun X ↦ -Complex.I * (v X:ℂ)) := by
  obtain ⟨C,hc⟩ := h.bounded
  obtain ⟨D,hd⟩ := h.smooth
  refine ⟨h.meas.complex_ofReal.aestronglyMeasurable,
    (measurable_const.mul h.slope.complex_ofReal).aestronglyMeasurable,⟨C,?_⟩,⟨D,?_⟩,?_⟩
  · simpa only [Complex.norm_real] using hc
  · simpa only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real] using hd
  intro X t
  rw [← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  exact (h.diff X t).ofReal_comp

theorem ScalarJet.slope_int (h : ScalarJet ℓ a u v) (hf : MemLp F 2 volume) :
    Integrable (fun X ↦ v X * ‖F X‖^2) volume := by
  obtain ⟨C,hc⟩ := h.smooth
  exact Integrable.bdd_mul (c := C) (normSq_int hf) h.slope.aestronglyMeasurable (ae_of_all _ hc)

theorem ScalarJet.value_int (h : ScalarJet ℓ a u v) (hf : MemLp F 2 volume) :
    Integrable (fun X ↦ u X^2 * ‖F X‖^2) volume := by
  obtain ⟨_,hu⟩ := h.complex.ess
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] using
    normSq_int (hu.lp hf)

theorem ScalarJet.divergence (h : ScalarJet ℓ a u v) (hf : Derivative (axisLine ℓ a) F P) :
    expect F v ≤ expect F (fun X ↦ u X^2)/2 + 2*normSq P := by
  let G := fun X ↦ (u X:ℂ) * F X
  obtain ⟨_,hu⟩ := h.complex.ess
  have hg : MemLp G 2 volume := hu.lp hf.1
  have he : -Complex.I * (expect F v : ℂ) = wavePair P G - wavePair G P := by
    have hx : wavePair G P = wavePair F (fun X ↦ (u X:ℂ) * P X) := by
      simp only [wavePair,G,map_mul,Complex.conj_ofReal]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hx,← h.complex.commutator hf,expect,← integral_complex_ofReal,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with X
    rw [Complex.ofReal_mul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    ring
  have hg' : expect F (fun X ↦ u X^2) = normSq G := by
    simp only [expect,normSq,G,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [hg',waveNorm_eq hg,waveNorm_eq hf.2.lim]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,← one_mul ‖_‖,← Complex.norm_I,← norm_neg Complex.I,
    ← norm_mul,he,wavePair_eq hf.2.lim hg,wavePair_eq hg hf.2.lim]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  nlinarith [sq_nonneg (‖hg.toLp G‖ - 2 * ‖hf.2.lim.toLp P‖)]

theorem uniform_norm_sum {ι : Type*} {s : Finset ι} {W : ι → Torus N → ℝ}
    (h : ∀ i ∈ s, ∃ C : ℝ, ∀ X, ‖W i X‖ ≤ C) :
    ∃ C : ℝ, ∀ X, ‖∑ i ∈ s, W i X‖ ≤ C := by
  choose! C hc using h
  exact ⟨∑ i ∈ s, C i,fun X ↦ (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ hc i hi X)⟩

theorem ScalarJet.sum {ι : Type*} {s : Finset ι} {w d : ι → Torus N → ℝ}
    (h : ∀ i ∈ s, ScalarJet ℓ a (w i) (d i)) :
    ScalarJet ℓ a (fun X ↦ ∑ i ∈ s, w i X) (fun X ↦ ∑ i ∈ s, d i X) :=
  ⟨Finset.measurable_fun_sum _ (fun i hi ↦ (h i hi).meas),
    Finset.measurable_fun_sum _ (fun i hi ↦ (h i hi).slope),
    uniform_norm_sum (fun i hi ↦ (h i hi).bounded),
    uniform_norm_sum (fun i hi ↦ (h i hi).smooth),
    fun X t ↦ HasDerivAt.fun_sum (fun i hi ↦ (h i hi).diff X t)⟩

end CoulombBEC
