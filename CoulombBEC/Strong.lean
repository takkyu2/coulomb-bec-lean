module

public import CoulombBEC.LogHessian

/-!
# Strong position-space convergence and integration of products
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {i : Axis N} {F G H U : FieldFn N}
    {A B : ℝ → FieldFn N}

def wavePair (F G : FieldFn N) := ∫ X, conj (F X) * G X

theorem wavePair_eq (hf : MemLp F 2 volume) (hg : MemLp G 2 volume) :
    wavePair F G = inner ℂ (hf.toLp F) (hg.toLp G) := by
  rw [wavePair,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with X hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm]

theorem waveNorm_eq (hf : MemLp F 2 volume) : normSq F = ‖hf.toLp F‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← wavePair_eq hf hf,wavePair,
    ← integral_re (show Integrable (fun X ↦ conj (F X)*F X) volume from
      (conjugate_lp hf).integrable_mul hf)]
  exact integral_congr_ae (ae_of_all _ fun X ↦ by
    simp only [← Complex.normSq_eq_conj_mul_self,Complex.sq_norm]
    rfl)

structure Strong (A : ℝ → FieldFn N) (F : FieldFn N) : Prop where
  seq : ∀ t, MemLp (A t) 2 volume
  lim : MemLp F 2 volume
  conv : Tendsto (fun t ↦ (seq t).toLp (A t)) (𝓝[>] 0) (𝓝 (lim.toLp F))

theorem Strong.from_sq (ha : ∀ t, MemLp (A t) 2 volume) (hf : MemLp F 2 volume)
    (hs : Tendsto (fun t ↦ normSq (fun X ↦ A t X - F X)) (𝓝[>] 0) (𝓝 0)) :
    Strong A F := by
  refine ⟨ha,hf,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have ht := hs.sqrt
  rw [Real.sqrt_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
  change √(normSq (A t-F)) = _
  rw [waveNorm_eq ((ha t).sub hf),MemLp.toLp_sub,Real.sqrt_sq (norm_nonneg _)]

theorem Strong.sq (h : Strong A F) :
    Tendsto (fun t ↦ normSq (fun X ↦ A t X - F X)) (𝓝[>] 0) (𝓝 0) := by
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp h.conv).pow 2
  rw [show (0:ℝ)^2 = 0 by norm_num] at hh
  refine hh.congr' (Eventually.of_forall fun t ↦ ?_)
  change _ = normSq (A t-F)
  rw [waveNorm_eq ((h.seq t).sub h.lim),MemLp.toLp_sub]

theorem Strong.pair (h : Strong A F) (k : Strong B G) :
    Tendsto (fun t ↦ wavePair (A t) (B t)) (𝓝[>] 0) (𝓝 (wavePair F G)) := by
  rw [wavePair_eq h.lim k.lim]
  exact (h.conv.inner (𝕜 := ℂ) k.conv).congr' (Eventually.of_forall fun t ↦
    (wavePair_eq (h.seq t) (k.seq t)).symm)

theorem Strong.add (h : Strong A F) (k : Strong B G) :
    Strong (fun t X ↦ A t X + B t X) (fun X ↦ F X + G X) := by
  refine ⟨fun t ↦ (h.seq t).add (k.seq t),h.lim.add k.lim,?_⟩
  simpa only [← MemLp.toLp_add] using! h.conv.add k.conv

theorem Strong.sub (h : Strong A F) (k : Strong B G) :
    Strong (fun t X ↦ A t X - B t X) (fun X ↦ F X - G X) := by
  refine ⟨fun t ↦ (h.seq t).sub (k.seq t),h.lim.sub k.lim,?_⟩
  simpa only [← MemLp.toLp_sub] using! h.conv.sub k.conv

theorem Strong.congr (h : Strong A F) (ha : ∀ t, A t =ᵐ[volume] B t) (hf : F =ᵐ[volume] G) :
    Strong B G := by
  have hb t := (memLp_congr_ae (ha t)).mp (h.seq t)
  have hg := (memLp_congr_ae hf).mp h.lim
  refine ⟨hb,hg,?_⟩
  rw [← h.lim.toLp_congr hg hf]
  exact h.conv.congr' (Eventually.of_forall fun t ↦ (h.seq t).toLp_congr (hb t) (ha t))

end CoulombBEC
