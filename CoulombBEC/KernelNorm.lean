module

public import CoulombBEC.WaveSize

/-!
# L² error bounds for a single bounded kernel on normalized volume
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F G : FieldFn N} {K J : Torus N → Torus N → ℝ} {c : ℝ}

theorem mean_norm_le_size (hf : MemLp F 2 volume) :
    (∫ X, ‖F X‖) ≤ waveSize F := by
  let a := ∫ X, ‖F X‖
  have h₁ := (hf.integrable (by norm_num)).norm
  have h₂ := normSq_int hf
  have h := integral_nonneg (μ:=volume)
    (f:=fun X ↦ ‖F X‖^2 - (2*a)*‖F X‖ + a^2) (fun X ↦ by
      change 0 ≤ ‖F X‖^2 - 2*a*‖F X‖ + a^2
      nlinarith only [sq_nonneg (‖F X‖-a)])
  rw [integral_add (f:=fun X ↦ ‖F X‖^2 - (2*a)*‖F X‖) (h₂.sub (h₁.const_mul _)) (integrable_const _),
    integral_sub h₂ (h₁.const_mul _),integral_const_mul,integral_const,probReal_univ,
    one_smul] at h
  apply le_of_sq_le_sq _ (waveSize_nn _)
  rw [waveSize_sq,normSq]
  dsimp [a] at h
  nlinarith only [h]

theorem waveSize_cap (h : ∀ᵐ X, ‖F X‖ ≤ c) (hc : 0 ≤ c) :
    waveSize F ≤ c := by
  apply le_of_sq_le_sq _ hc
  rw [waveSize_sq,normSq]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_const (c^2)) (h.mono fun _ hx ↦ pow_le_pow_left₀ (norm_nonneg _) hx _)).trans_eq ?_
  simp

def kernelOp (K : Torus N → Torus N → ℝ) (F : FieldFn N) : FieldFn N :=
  fun X ↦ ∫ Y, (K X Y : ℂ) * F Y

def RowFinite (K : Torus N → Torus N → ℝ) : Prop :=
  ∀ X, MemLp (K X) 2 volume

theorem row_cont (h : ∀ X, Continuous (K X)) : RowFinite K :=
  fun X ↦ (h X).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem kernelOp_error (hK : RowFinite K) (hJ : RowFinite J)
    (he : ∀ᵐ X, ∀ᵐ Y, |K X Y - J X Y| ≤ c) (hc : 0 ≤ c) (hf : MemLp F 2 volume) :
    waveSize (kernelOp K F - kernelOp J F) ≤ c * waveSize F := by
  apply waveSize_cap _ (mul_nonneg hc (waveSize_nn _))
  filter_upwards [he] with X hx
  rw [Pi.sub_apply,kernelOp,kernelOp,← integral_sub
    (f:=fun Y ↦ (K X Y:ℂ)*F Y) (g:=fun Y ↦ (J X Y:ℂ)*F Y) ((hK X).ofReal.integrable_mul hf)
    ((hJ X).ofReal.integrable_mul hf)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_norm_le_size hf) hc)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hf.integrable (by norm_num)).norm.const_mul _)
  filter_upwards [hx] with Y hy
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

theorem waveSize_add_le (hf : MemLp F 2 volume) (hg : MemLp G 2 volume) :
    waveSize F ≤ waveSize (F-G) + waveSize G := by
  simpa only [sub_zero] using waveSize_triangle hf hg (MemLp.zero ..)

end CoulombBEC
