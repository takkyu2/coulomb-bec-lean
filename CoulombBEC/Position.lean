module

public import CoulombBEC.Contractions
public import CoulombBEC.Bottom

/-!
# Identification of the position and momentum quadratic forms
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F G : FieldFn N} {ℓ : ℝ} {f : Amp N}

theorem complex_sq_re_im (a : ℂ) : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

theorem FiniteEnergy.parts (h : FiniteEnergy ℓ F) :
    Domain ℓ (realPart (fc F)) ∧ Domain ℓ (imagPart (fc F)) := by
  have hm := (fourier_mass h.1).summable
  have hk := h.2
  simp only [complex_sq_re_im, mul_add] at hm hk
  have hp (k : Config N) := free_nonneg ℓ k
  refine ⟨⟨hm.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun _ ↦
    le_add_of_nonneg_right (sq_nonneg _),
    hk.of_nonneg_of_le (fun k ↦ mul_nonneg (hp k) (sq_nonneg _)) fun k ↦
      le_add_of_nonneg_right (mul_nonneg (hp k) (sq_nonneg _))⟩, ?_⟩
  exact ⟨hm.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun _ ↦
      le_add_of_nonneg_left (sq_nonneg _),
    hk.of_nonneg_of_le (fun k ↦ mul_nonneg (hp k) (sq_nonneg _)) fun k ↦
      le_add_of_nonneg_left (mul_nonneg (hp k) (sq_nonneg _))⟩

theorem FiniteEnergy.mass_eq (h : FiniteEnergy ℓ F) :
    normSq F = complexMass (fc F) := by
  rw [← (fourier_mass h.1).tsum_eq,complexMass,mass,mass,← h.parts.1.1.tsum_add h.parts.2.1]
  exact tsum_congr fun _ ↦ complex_sq_re_im _

theorem FiniteEnergy.kinetic_eq (h : FiniteEnergy ℓ F) :
    positionKinetic ℓ F = kinetic ℓ (realPart (fc F)) + kinetic ℓ (imagPart (fc F)) := by
  rw [positionKinetic, kinetic, kinetic, ← h.parts.1.2.tsum_add h.parts.2.2]
  exact tsum_congr fun _ ↦ by rw [complex_sq_re_im,mul_add]; rfl

def positionPotential (ℓ : ℝ) (F : FieldFn N) :=
  interaction (green ℓ) (realPart (fc F)) (realPart (fc F)) +
    interaction (green ℓ) (imagPart (fc F)) (imagPart (fc F))

def positionForm (ℓ : ℝ) (F : FieldFn N) := positionKinetic ℓ F + positionPotential ℓ F

theorem FiniteEnergy.form_eq (h : FiniteEnergy ℓ F) :
    positionForm ℓ F = complexForm ℓ (fc F) := by
  rw [positionForm, h.kinetic_eq, positionPotential, complexForm, form, form]
  ring

theorem field_of_domain (h : Domain ℓ f) :
    ∃ F : FieldFn N, FiniteEnergy ℓ F ∧ fc F = embed f ∧ normSq F = mass f ∧
      positionForm ℓ F = form ℓ f := by
  have hv : Summable (fun k ↦ ‖embed f k‖ ^ 2) := by
    simpa [embed] using h.1
  obtain ⟨F,hF,hh⟩ := fourier_exists hv
  have he : FiniteEnergy ℓ F := by
    refine ⟨hF,?_⟩
    simpa [hh,embed] using h.2
  exact ⟨F,he,hh,by simp [he.mass_eq, hh, complexMass], by simp [he.form_eq, hh, complexForm]⟩

def probabilityFn (F : FieldFn N) : FieldFn N := fun x ↦ (‖F x‖ ^ 2 : ℝ)

theorem corr_field (h : FiniteEnergy ℓ F) (v : Config N) :
    corr (realPart (fc F)) (realPart (fc F)) v + corr (imagPart (fc F)) (imagPart (fc F)) v =
      (fc (probabilityFn F) v).re := by
  have hh := fourier_prod h.1 (character_mul h.1 (-v))
  simp only [fc_modulate] at hh
  have hg : (∫ x, conj (F x) * (character (-v) x * F x)) = fc (probabilityFn F) v := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [probabilityFn, mul_left_comm (conj _),
      Complex.conj_mul', Complex.ofReal_pow]
  rw [← hg, corr, corr,
    ← (h.parts.1.corr_sum h.parts.1 v).tsum_add (h.parts.2.corr_sum h.parts.2 v)]
  refine Eq.trans ?_ (RCLike.hasSum_re ℂ hh).tsum_eq
  exact tsum_congr fun k ↦ by simp [realPart,imagPart]

variable {b : Box} {E : ℝ}

def PositionMin (b : Box) (E : ℝ) (F : FieldFn b.N) :=
  FiniteEnergy b.side F ∧ positionForm b.side F = E * normSq F

theorem Bottom.position (h : Bottom b E) {U : FieldFn b.N} (hu : FiniteEnergy b.side U) :
    E * normSq U ≤ positionForm b.side U := by
  rw [hu.mass_eq,hu.form_eq,complexMass,complexForm,mul_add]
  exact add_le_add (h _ hu.parts.1) (h _ hu.parts.2)

end CoulombBEC
