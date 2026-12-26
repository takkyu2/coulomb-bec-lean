module

public import CoulombBEC.JointHeat
public import CoulombBEC.HeatClosure
public import CoulombBEC.Reality

/-!
# Concrete positive integral operator realizing the free heat multipliers
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ s : ℝ} {F : FieldFn N}
attribute [local instance] torus_neg

def jointMove (ℓ s : ℝ) (F : FieldFn N) (X : Torus N) :=
  ∫ Y, F Y * (jointHeat ℓ s (X - Y):ℂ)

theorem jointMove_cont (hl : 0 < ℓ) (hs : 0 < s) (hf : Integrable F volume) :
    Continuous (jointMove ℓ s F) := by
  have hv := Complex.continuous_ofReal.comp (jointHeat_cont (N:=N) hl hs)
  obtain ⟨C,hc⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hv
  refine continuous_of_dominated
    (F:=fun X Y ↦ F Y * (jointHeat ℓ s (X-Y):ℂ))
    (fun X ↦ hf.aestronglyMeasurable.mul
      (hv.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun X ↦ ae_of_all _ fun Y ↦ ?_) (hf.norm.mul_const C)
    (ae_of_all _ fun Y ↦ continuous_const.mul (hv.comp (continuous_id.sub continuous_const)))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)

theorem jointMove_pair (hl : 0 < ℓ) (hs : 0 < s) (hf : MemLp F 2 volume) :
    HeatPair ℓ s F (jointMove ℓ s F) := by
  have hu := Complex.continuous_ofReal.comp (jointHeat_cont (N:=N) hl hs)
  have hk : MemLp (fun X : Torus N ↦ (jointHeat ℓ s X:ℂ)) 2 volume :=
    hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hf,(jointMove_cont hl hs (hf.integrable (by norm_num))).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _),fun k ↦ ?_⟩
  rw [← jointHeat_fc hl hs k,mul_comm]
  have hi := integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (fc_integrable hf k) (fc_integrable hk k)
  refine Eq.trans ?_ hi
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  change character (-k) X * jointMove ℓ s F X =
    ∫ Y, character (-k) Y * F Y * (character (-k) (X-Y) * (jointHeat ℓ s (X-Y):ℂ))
  rw [jointMove,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Y ↦ ?_)
  rw [show character (-k) X = character (-k) Y * character (-k) (X-Y) by
      rw [← character_translate,show Y + (X-Y) = X by abel]]
  ring

end CoulombBEC
