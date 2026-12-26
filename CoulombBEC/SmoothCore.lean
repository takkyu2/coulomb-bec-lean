module

public import CoulombBEC.Expansion
public import CoulombBEC.CoreLimit
public import CoulombBEC.TrialLower
public import CoulombBEC.StrongProduct

/-!
# Smooth position representatives of kinetic energy truncations
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {s : Finset (Config N)} {f : Amp N} {F : FieldFn N}
    {A : ℝ → FieldFn N} {H : Torus N → ℝ}

theorem OnCore.smooth_rep (h : OnCore s f) (ℓ : ℝ) :
    ∃ F, BoxSmooth ℓ F ∧ RealWave F f := by
  refine ⟨expansion s id f,?_,?_,fun k ↦ ?_⟩
  · have he : expansion s id f = ∑ x ∈ s, (f x:ℂ) • (character x : FieldFn N) := by
      funext X
      simp [expansion]
    rw [he]
    exact BoxSmooth.sum fun x _ ↦ (BoxSmooth.phase ℓ x).scale _
  · exact (expansion_continuous s id f).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have he (x : Config N) : (∫ X, character (-k) X * ((f x:ℂ) * character x X)) =
        if x = k then (f x:ℂ) else 0 := by
      simp only [mul_left_comm (character (-k) _),← character_add,integral_const_mul,
        character_integral,neg_add_eq_zero,mul_ite,mul_one,mul_zero,eq_comm (a:=k)]
    simp only [fc,expansion,id,mul_sum]
    rw [integral_finsetSum]
    · by_cases hk : k ∈ s
      · simp [he,hk]
      · simp [he,hk,h k hk]
    · intro x _
      exact torus_integrable ((character (-k)).continuous.mul
        (continuous_const.mul (character x).continuous))

theorem Strong.expect_limit (h : Strong A F) (hc : Continuous H) :
    Tendsto (fun t ↦ expect (A t) H) (𝓝[>] 0) (𝓝 (expect F H)) := by
  let U : FieldFn N := fun X ↦ H X
  have hu : Continuous U := Complex.continuous_ofReal.comp hc
  obtain ⟨C,hc'⟩ := isCompact_univ.bddAbove_image hu.norm.continuousOn
  have hb : Essential U C :=
    ⟨hu.aestronglyMeasurable,ae_of_all _ fun X ↦ hc' (Set.mem_image_of_mem _ (Set.mem_univ X))⟩
  have he (B : FieldFn N) : wavePair B (fun X ↦ U X * B X) = (expect B H:ℂ) := by
    rw [wavePair,expect,← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    simp only [U,mul_left_comm (conj _),Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow]
  simpa only [Function.comp_def,he,Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp (h.pair (h.mul hb))

def coreIndex (t : ℝ) := ⌊t⁻¹⌋₊

theorem coreIndex_top : Tendsto coreIndex (𝓝[>] 0) atTop :=
  tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero

theorem cut_strong (hf : Domain ℓ f) (hF : RealWave F f) {B : ℕ → FieldFn N}
    (hb : ∀ n, RealWave (B n) (testCut ℓ n f)) :
    Strong (fun t ↦ B (coreIndex t)) F := by
  refine Strong.from_sq (fun t ↦ (hb _).lp) hF.lp ?_
  suffices hn : Tendsto (fun n ↦ normSq (fun X ↦ B n X - F X)) atTop (𝓝 0) from
    hn.comp coreIndex_top
  have he (n) : normSq (fun X ↦ B n X - F X) = ∑' k, (testCut ℓ n f k - f k)^2 := by
    rw [← (fourier_mass (F:=fun X ↦ B n X - F X) ((hb n).lp.sub hF.lp)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [fc_sub (hb n).lp hF.lp,(hb n).formula,hF.formula,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [he]
  have ht : Tendsto (fun n ↦ ∑' k, (testCut ℓ n f k - f k)^2) atTop
      (𝓝 (∑' _ : Config N, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hf.1 (fun k ↦ ?_)
      (Eventually.of_forall fun n k ↦ ?_)
    · simpa using ((testCut_limit ℓ f k).sub_const (f k)).pow 2
    · unfold testCut
      split <;> simp [Real.norm_eq_abs,sq_nonneg]
  simpa using ht

end CoulombBEC
