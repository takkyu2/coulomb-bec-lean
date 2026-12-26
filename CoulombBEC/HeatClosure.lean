module

public import CoulombBEC.HeatModes
public import CoulombBEC.SmoothCore

/-!
# Removing the momentum cutoff in weighted heat estimates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ t ε : ℝ} {W U : Torus N → ℝ} {F G : FieldFn N}

structure HeatPair (ℓ t : ℝ) (F G : FieldFn N) : Prop where
  start : MemLp F 2 volume
  finish : MemLp G 2 volume
  modes : ∀ k, fc G k = (dampCoeff ℓ t k:ℂ)*fc F k

theorem HeatPair.zero (hf : MemLp F 2 volume) (ℓ : ℝ) : HeatPair ℓ 0 F F :=
  ⟨hf,hf,by simp [dampCoeff]⟩

theorem fc_damp (ℓ t : ℝ) (s : Finset (Config N)) (v : Config N → ℂ) (k : Config N) :
    fc (dampCut ℓ s v t) k = if k ∈ s then (dampCoeff ℓ t k:ℂ) * v k else 0 := by
  have he (x : Config N) : (∫ X, character (-k) X *
      ((dampCoeff ℓ t x:ℂ) * v x * character x X)) =
        if x = k then (dampCoeff ℓ t x:ℂ) * v x else 0 := by
    simp only [mul_left_comm (character (-k) _),← character_add,integral_const_mul,
      character_integral,neg_add_eq_zero,mul_ite,mul_one,mul_zero,eq_comm (a:=k)]
  simp only [fc,dampCut,dampMode,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [integral_finsetSum]
  · simp [he]
  exact fun x _ ↦ cont_int ((character (-k)).continuous.mul
    (continuous_const.mul (character x).continuous))

def dampApprox (hl : 0 < ℓ) (F : FieldFn N) (t r : ℝ) :=
  dampCut ℓ (free_sublevel_finite hl (coreIndex r)).toFinset (fc F) t

theorem HeatPair.cut_strong (h : HeatPair ℓ t F G) (hl : 0 < ℓ) :
    Strong (dampApprox hl F t) G := by
  have ha (r) : MemLp (dampApprox hl F t r) 2 volume :=
    (((cutArc hl _ (fc F)).smooth t).form_domain hl).1
  refine Strong.from_sq ha h.finish ?_
  have he (r) : normSq (fun X ↦ dampApprox hl F t r X - G X) =
      ∑' k, if free ℓ k ≤ coreIndex r then 0 else ‖fc G k‖^2 := by
    rw [← (fourier_mass (F:=fun X ↦ dampApprox hl F t r X - G X) ((ha r).sub h.finish)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [fc_sub (ha r) h.finish,dampApprox,fc_damp,← h.modes]
    simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    split <;> simp
  simp only [he]
  have ht : Tendsto (fun r ↦ ∑' k, if free ℓ k ≤ coreIndex r then 0 else ‖fc G k‖^2)
      (𝓝[>] 0) (𝓝 (∑' _ : Config N, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (fourier_mass h.finish).summable
      (fun k ↦ ?_) (Eventually.of_forall fun r k ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop.comp coreIndex_top).eventually
        (eventually_ge_atTop (free ℓ k))] with r hr
      exact (ite_eq_left hr).symm
    split <;> simp
  simpa using ht

theorem Strong.weighted_norm {A : ℝ → FieldFn N} (h : Strong A F) (hu : Continuous U) :
    Tendsto (fun r ↦ normSq (weightedWave U (A r))) (𝓝[>] 0) (𝓝 (normSq (weightedWave U F))) := by
  simpa only [normSq,weightedWave,expWeight,complexifyField,Function.comp_apply,Pi.mul_apply,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,expect] using
      h.expect_limit (H:=fun X ↦ Real.exp (U X)^2) ((Real.continuous_exp.comp hu).pow 2)

theorem HeatPair.over_interval {s δ : ℝ} (hp : HeatPair ℓ s F G)
    (hu : BoxSmooth ℓ U) (hw : BoxSmooth ℓ W) (hl : 0 < ℓ) (hs : s ∈ Set.Icc 0 δ)
    (hf : ∀ t ∈ Set.Icc 0 δ, TestFloor ℓ 0 (W - realDir ℓ (movingTest U W t))) :
    normSq (weightedWave (movingTest U W s) G) ≤ normSq (weightedWave U F) := by
  exact le_of_tendsto_of_tendsto'
    ((hp.cut_strong hl).weighted_norm ((moving_smooth hu hw s).cont hl))
    (((HeatPair.zero hp.start ℓ).cut_strong hl).weighted_norm (hu.cont hl))
    (fun r ↦ (cutArc hl (free_sublevel_finite hl (coreIndex r)).toFinset (fc F)).over_interval hu hw hl hs hf)

theorem TestFloor.heat_bound (h : TestFloor ℓ ε (W - realDir ℓ U)) (he : 0 < ε)
    (hu : BoxSmooth ℓ U) (hw : BoxSmooth ℓ W) (hl : 0 < ℓ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc 0 δ, ∀ {F G : FieldFn N}, HeatPair ℓ s F G →
      normSq (weightedWave (movingTest U W s) G) ≤ normSq (weightedWave U F) := by
  obtain ⟨δ,hδ,hf⟩ := h.start_move he hu hw hl
  exact ⟨δ,hδ,fun _ hs _ _ hp ↦ hp.over_interval hu hw hl hs hf⟩

end CoulombBEC
