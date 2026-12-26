module

public import CoulombBEC.Reality

/-!
# Clipped logarithmic test fields with real Fourier coefficients
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F G P Q : FieldFn N}

def clipField (n : ℕ) (u : ℂ) : ℂ := if ‖u‖ ≤ (n:ℝ) then u else 0

theorem clipField_bound (n : ℕ) (u : ℂ) : ‖clipField n u‖ ≤ (n:ℝ) := by
  unfold clipField
  split
  · assumption
  · simp

theorem clipField_conj (n : ℕ) (u : ℂ) : clipField n (conj u) = conj (clipField n u) := by
  by_cases h : ‖u‖ ≤ (n:ℝ) <;> simp [clipField,h]

theorem RealCoeffs.clip (h : RealCoeffs F) (n : ℕ) :
    RealCoeffs (fun X ↦ clipField n (F X)) := by
  have hc : Measurable (clipField n) :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
  refine ⟨(hc.comp_aemeasurable h.1.aemeasurable).aestronglyMeasurable,?_⟩
  filter_upwards [h.2] with X hx
  rw [hx,clipField_conj]

def optimal (f g p q : ℂ) := (q * conj f + g * conj p) / (f * conj f)

theorem RealCoeffs.optimalField (hf : RealCoeffs F) (hg : RealCoeffs G)
    (hp : RealCoeffs P) (hq : RealCoeffs Q) :
    RealCoeffs (fun X ↦ optimal (F X) (G X) (P X) (Q X)) :=
  ((hq.mul hf.star).add (hg.mul hp.star)).div (hf.mul hf.star)

theorem RealCoeffs.bounded_mul (h : RealCoeffs F) {C : ℝ} (hb : ∀ X, ‖F X‖ ≤ C)
    (hg : RealCoeffs G) (hg' : MemLp G 2 volume) :
    RealWave (fun X ↦ F X * G X) (realPart (fc (fun X ↦ F X * G X))) :=
  (h.mul hg).represent (hg'.of_le_mul (h.mul hg).1 (c := C)
    (ae_of_all _ fun X ↦ (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hb X) (norm_nonneg _))))

theorem optimal_identity (n : ℕ) (f g p q : ℂ) :
    let u := clipField n (optimal f g p q)
    (conj p * (conj u * g) + conj q * (u * f)).re = ‖u*f‖^2 := by
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hf : f ≠ 0 := by
    intro he
    apply hu
    simp [u,clipField,optimal,he]
  have he : u * (f * conj f) = q * conj f + g * conj p := by
    unfold u clipField
    split
    · exact div_mul_cancel₀ _ (mul_ne_zero hf (by simpa using hf))
    · exact (hu (ite_eq_right (by assumption))).elim
  have hw : conj p * (conj u * g) + conj (conj q * (u * f)) = u*f * conj (u*f) := by
    simp only [map_mul,Complex.conj_conj]
    linear_combination -conj u * he
  rw [Complex.mul_conj,← Complex.sq_norm] at hw
  simpa only [Complex.add_re,Complex.conj_re,Complex.ofReal_re] using congrArg Complex.re hw

end CoulombBEC
