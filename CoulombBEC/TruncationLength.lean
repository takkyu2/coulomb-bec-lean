module

public import CoulombBEC.InfinitesimalMotion

/-!
# Summed clipping error on the actual many-body wave
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {P R δ : ℝ} {t : Finset Wave} {c : Wave → ℝ}

theorem len_scale {x : ℝ} (hx : 0 ≤ x) (p : Vec b) :
    len b ((x:ℂ) • p) = x * len b p := by
  simp only [len,show ∀ i, ((x:ℂ) • p) i = fun X ↦ (x:ℂ)*p i X from fun i ↦ rfl,
    waveSize_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,rms,mul_pow,← mul_expect,
    sqrt_mul (sq_nonneg x),sqrt_sq hx]
  ring

theorem valid_times {u : Vec b} {C : ℝ} (hF : MemLp F 2 volume) (hu : Control b u δ C) :
    Valid b (times b u F) := fun i ↦ (hu.ess i).lp hF

theorem clipping_length (hF : RealWave F ψ) (hδ : 0 < δ) (hd : δ ≤ 1)
    {C : ℝ} (hu : Control b (light b t c δ) δ C) :
    len b (times b (raw b t c) F - times b (light b t c δ) F) ^ 2 ≤
      exceptionalLoad b t c F / (b.N:ℝ)^2 / δ^2 / b.volume := by
  rw [len_sq,exceptionalLoad]
  apply div_le_div_of_nonneg_right _ b.vol_pos.le
  rw [sum_div,sum_div]
  have hv := (valid_raw hF t c).minus (valid_times hF.lp hu)
  apply sum_le_sum
  intro i _
  have hh := expect_int hF.lp (exceptional_cont b.num_pos (fieldValue_cont t c i))
  rw [normSq,expect,← integral_div,← integral_div]
  refine integral_mono (normSq_int (hv i)) ((hh.div_const _).div_const _) fun X ↦ ?_
  simp only [Pi.sub_apply,times,raw,light,← sub_mul,norm_mul,mul_pow]
  have he := clip_error hδ hd (velo b (fieldValue t c i X))
  rw [clip_rescale b.num_pos (velo_norm ..)] at he
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg ‖F X‖)).trans_eq (by ring)

end Walk

end CoulombBEC
