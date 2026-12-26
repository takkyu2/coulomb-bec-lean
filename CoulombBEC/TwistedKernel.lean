module

public import CoulombBEC.PointIteration
public import CoulombBEC.MatrixTransfer
public import CoulombBEC.CappedWeight

/-!
# Conjugating integral kernels by a continuous test function
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {N : ℕ} {ℓ s : ℝ} {U V : Torus N → ℝ}

def twistedHeat (ℓ s : ℝ) (U : Torus N → ℝ) (X Y : Torus N) :=
  exp (U X) * exp (-U Y) * jointHeat ℓ s (X-Y)

def twistedStep (ℓ s : ℝ) (U V : Torus N → ℝ) (X Y : Torus N) :=
  V X * twistedHeat ℓ s U X Y

theorem twistedHeat_cont (hl : 0 < ℓ) (hs : 0 < s) (hu : Continuous U) :
    Continuous (Function.uncurry (twistedHeat ℓ s U)) := by
  unfold Function.uncurry twistedHeat
  exact ((hu.comp continuous_fst).rexp.mul (hu.comp continuous_snd).neg.rexp).mul
    ((jointHeat_cont hl hs).comp (continuous_fst.sub continuous_snd))

theorem twistedStep_cont (hl : 0 < ℓ) (hs : 0 < s) (hu : Continuous U) (hv : Continuous V) :
    Continuous (Function.uncurry (twistedStep ℓ s U V)) :=
  (hv.comp continuous_fst).mul (twistedHeat_cont hl hs hu)

theorem twistedStep_row (hl : 0 < ℓ) (hs : 0 < s) (hu : Continuous U)
    (V : Torus N → ℝ) : RowFinite (twistedStep ℓ s U V) :=
  row_cont fun _ ↦ continuous_const.mul
    ((twistedHeat_cont hl hs hu).comp (continuous_const.prodMk continuous_id))

theorem twistedHeat_op (ℓ s : ℝ) (U : Torus N → ℝ) (F : FieldFn N) :
    kernelOp (twistedHeat ℓ s U) F =
      weightedWave U (jointMove ℓ s (weightedWave (-U) F)) := by
  funext X
  simp only [kernelOp,weightedWave,expWeight,complexifyField,Function.comp_apply,Pi.mul_apply,
    jointMove,Pi.neg_apply,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Y ↦ ?_)
  simp only [twistedHeat,Complex.ofReal_mul]
  ring

theorem weight_cancel (U : Torus N → ℝ) (F : FieldFn N) :
    weightedWave U (weightedWave (-U) F) = F := by
  funext X
  simp only [weightedWave,expWeight,complexifyField,Pi.mul_apply,Function.comp_apply,
    Pi.neg_apply,← mul_assoc,← Complex.ofReal_mul,← exp_add,add_neg_cancel,exp_zero,
    Complex.ofReal_one,one_mul]

theorem twistedStep_op (b : Box) (E s : ℝ) (U : Torus b.N → ℝ) (F : FieldFn b.N) :
    kernelOp (twistedStep b.side s U (boltzWeight b E s)) F =
      weightedWave U (jointStep b E s (weightedWave (-U) F)) := by
  funext X
  have hh : kernelOp (twistedStep b.side s U (boltzWeight b E s)) F X =
      (boltzWeight b E s X:ℂ) * kernelOp (twistedHeat b.side s U) F X := by
    simp only [kernelOp,twistedStep,Complex.ofReal_mul,mul_assoc,integral_const_mul]
  rw [hh,twistedHeat_op]
  simp only [boltzWeight,jointStep,pointLayer,weightedWave,expWeight,complexifyField,Pi.mul_apply,
    Function.comp_apply]
  ring

end CoulombBEC
