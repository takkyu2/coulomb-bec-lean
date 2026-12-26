module

public import CoulombBEC.Parseval

/-!
# Discrete spectral measures and first-moment weighting
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open scoped ENNReal

variable {ι : Type*}

variable {ω c : ι → ℝ}

theorem lines_mass (ω : ι → ℝ) {C : ℝ} (hp : ∀ i, 0 ≤ c i) (hs : HasSum c C) :
    lines ω c Set.univ = ENNReal.ofReal C := by
  rw [lines, Measure.sum_apply _ MeasurableSet.univ, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hp hs.summable]
  exact tsum_congr fun i ↦ by rw [smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]

theorem lines_integral [Countable ι] (hp : ∀ i, 0 ≤ c i) {F : ℝ → ℝ} {M : ℝ}
    (hs : HasSum (fun i ↦ c i * F (ω i)) M) :
    Integrable F (lines ω c) ∧ (∫ x, F x ∂lines ω c) = M := by
  have h : Integrable F (lines ω c) := by
    unfold lines
    refine integrable_sum_measure (fun i ↦ (integrable_dirac (by simp)).smul_measure
      ENNReal.ofReal_ne_top) ?_
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (hp _)]
    simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp _)] using hs.summable.norm
  refine ⟨h, ?_⟩
  unfold lines at h ⊢
  rw [integral_sum_measure h, ← hs.tsum_eq]
  exact tsum_congr fun i ↦ by rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (hp i), smul_eq_mul]

theorem lines_weighted (ω : ι → ℝ) (t : ℝ) (hp : ∀ i, 0 ≤ c i) :
    fSum t (lines ω c) = lines ω (fun i ↦ c i * (ω i / t)) := by
  ext s hs
  rw [fSum, withDensity_apply _ hs, lines, lines, Measure.sum_apply _ hs,
    ← lintegral_indicator hs, lintegral_sum_measure]
  refine tsum_congr fun i ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_apply, Measure.dirac_apply,
    smul_eq_mul, ENNReal.ofReal_mul (hp i)]
  by_cases hi : ω i ∈ s <;> simp [hi]

theorem lines_positive (hw : ∀ i, 0 ≤ ω i) (c : ι → ℝ) :
    lines ω c (Set.Iio 0) = 0 := by
  rw [lines, Measure.sum_apply _ measurableSet_Iio]
  simp [smul_apply, fun i ↦ not_lt.mpr (hw i)]

theorem Family.countable {b : Box} {S : Set (Amp b.N)} (h : Family b S) : Countable S := by
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion (fun n : ℕ ↦ (h.finite (n : ℝ)).countable)).mono ?_
  intro i _
  obtain ⟨n, hn⟩ := exists_nat_ge (form b.side i.val)
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

end CoulombBEC
