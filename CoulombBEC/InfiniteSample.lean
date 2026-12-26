module

public import CoulombBEC.RelativeSeries

/-!
# The finite sampled electric field converges in the ground state quadratic form
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R : ℝ} {i j : Fin N} {u : Wave → ℝ}
variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {A : ℝ}

def sampleSeries (u : Wave → ℝ) (i : Fin N) (X : Torus N) := ∑ j, pairSeries u i j X

theorem sampleSeries_cont (h : Summable u) (i : Fin N) : Continuous (sampleSeries u i) := by
  refine continuous_finsetSum _ fun j _ ↦ (siteSeries_cont h).comp ?_
  unfold relativeSite site
  fun_prop

theorem sampleSeries_limit (h : Summable u) (i : Fin N) (X : Torus N) :
    Tendsto (fun t : Finset Wave ↦ fieldValue t u i X) atTop (𝓝 (conj (sampleSeries u i X))) := by
  rw [sampleSeries,map_sum]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  have ht := (pairSeries_sum h i j X).map (starRingEnd ℂ) Complex.continuous_conj
  simp only [Function.comp_def,map_mul,Complex.conj_ofReal] at ht
  simp only [kernelValue,trigSum,character_neg]
  exact ht

theorem fieldValue_cap (h : Summable u) (t : Finset Wave) (i : Fin N) (X : Torus N) :
    ‖fieldValue t u i X‖ ≤ N * ∑' q, |u q| := by
  rw [fieldValue]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ : Fin N, ∑' q, |u q|) ?_ ?_)
  · refine sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans ?_
    simp only [norm_mul,character_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact h.abs.sum_le_tsum t fun q _ ↦ abs_nonneg _
  simp [nsmul_eq_mul]

theorem sampleSeries_expect (h : Summable u) (hF : RealWave F ψ) (i : Fin b.N) :
    Tendsto (fun t ↦ mass (taggedField t u ψ i)) atTop
      (𝓝 (∫ X, ‖sampleSeries u i X‖^2 ∂positionLaw F)) := by
  have hg : Integrable (fun _ : Torus b.N ↦ ((b.N:ℝ) * ∑' q, |u q|)^2) (positionLaw F) :=
    (position_int hF.lp).mpr ((normSq_int hF.lp).const_mul _)
  have hx (t : Finset Wave) : Continuous (fieldValue t u i) :=
    (field_observable 1 t u i).cont.1
  have hv := tendsto_integral_filter_of_dominated_convergence
    (F:=fun t X ↦ ‖fieldValue t u i X‖^2) (f:=fun X ↦ ‖sampleSeries u i X‖^2)
    (l:=atTop) _ (Eventually.of_forall fun t ↦ ((hx t).norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun X ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (fieldValue_cap h t i X) 2)
    hg (ae_of_all _ fun X ↦ by
      simpa only [Complex.norm_conj] using (sampleSeries_limit h i X).norm.pow 2)
  refine hv.congr' (Eventually.of_forall fun t ↦ ?_)
  rw [positionLaw_integral hF,(hF.tagged t u i).norm_mul]

def samplePower (b : Box) (u : Wave → ℝ) (X : Torus b.N) :=
  ∑ i, ‖sampleSeries u i X‖^2

theorem Ground.sample_power (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hu : Summable u) (ha : 0 < A)
    (he : ∀ t, FieldDecay b.side A u t) :
    IntBudget (positionLaw F) (samplePower b u) (4 * electricScale b A) := by
  have hi (i : Fin b.N) (_ : i ∈ univ) :
      Integrable (fun X ↦ ‖sampleSeries u i X‖^2) (positionLaw F) :=
    (position_int hF.lp).mpr (expect_int hF.lp ((sampleSeries_cont hu i).norm.pow 2))
  refine ⟨integrable_finsetSum univ hi,?_⟩
  unfold samplePower
  rw [integral_finsetSum _ hi]
  exact le_of_tendsto' (tendsto_finsetSum univ (fun i _ ↦ sampleSeries_expect hu hF i))
    fun t ↦ h.electric_tail hl hd ha (he t)

end CoulombBEC
