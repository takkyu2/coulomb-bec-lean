module

public import CoulombBEC.StepEstimate

/-!
# L² sizes and differences for finite products of heat and point-potential steps
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F G H : FieldFn N} {A : ℝ → FieldFn N} {K : ℝ}

def waveSize (F : FieldFn N) := Real.sqrt (normSq F)

theorem waveSize_nn (F : FieldFn N) : 0 ≤ waveSize F := Real.sqrt_nonneg _

theorem waveSize_sq (F : FieldFn N) : waveSize F ^ 2 = normSq F :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

theorem waveSize_eq (h : MemLp F 2 volume) : waveSize F = ‖h.toLp F‖ := by
  rw [waveSize,waveNorm_eq h,Real.sqrt_sq (norm_nonneg _)]

theorem waveSize_scale (c : ℂ) (F : FieldFn N) :
    waveSize (fun X ↦ c * F X) = ‖c‖*waveSize F := by
  apply (sq_eq_sq₀ (waveSize_nn _) (mul_nonneg (norm_nonneg _) (waveSize_nn _))).mp
  rw [waveSize_sq,mul_pow,waveSize_sq]
  simp only [normSq,norm_mul,mul_pow,integral_const_mul]

theorem waveSize_bound (hk : 0 ≤ K) (he : normSq F ≤ K^2*normSq G) :
    waveSize F ≤ K * waveSize G := by
  apply (sq_le_sq₀ (waveSize_nn _) (mul_nonneg hk (waveSize_nn _))).mp
  rwa [waveSize_sq,mul_pow,waveSize_sq]

theorem waveSize_congr (he : F =ᵐ[volume] G) : waveSize F = waveSize G := by
  have hh : normSq F = normSq G := integral_congr_ae (he.mono fun _ hx ↦ by simp only [hx])
  rw [waveSize,hh,waveSize]

theorem waveSize_triangle (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (hh : MemLp H 2 volume) :
    waveSize (F-H) ≤ waveSize (F-G) + waveSize (G-H) := by
  rw [waveSize_eq (hf.sub hh),waveSize_eq (hf.sub hg),waveSize_eq (hg.sub hh),
    hf.toLp_sub hh,hf.toLp_sub hg,hg.toLp_sub hh]
  exact norm_sub_le_norm_sub_add_norm_sub ..

theorem Strong.waveSize_limit (h : Strong A F) :
    Tendsto (fun t ↦ waveSize (A t)) (𝓝[>] 0) (𝓝 (waveSize F)) := by
  rw [waveSize_eq h.lim]
  exact h.conv.norm.congr' (Eventually.of_forall fun t ↦ (waveSize_eq (h.seq t)).symm)

@[simp] theorem waveSize_zero (N : ℕ) : waveSize (0 : FieldFn N) = 0 := by
  simp [waveSize,normSq]

end CoulombBEC
