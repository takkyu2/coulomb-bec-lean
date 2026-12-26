module

public import CoulombBEC.PairAngle

/-!
# Local phase and first-order freezing errors at the short length scale
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ r : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def frozenError (i : Fin N) (p : Wave) (X : Torus N) : FieldFn N :=
  (character (kick i p) : FieldFn N) - (fun _ ↦ character (kick i p) X)

theorem frozen_smooth (ℓ : ℝ) (i : Fin N) (p : Wave) (X : Torus N) :
    BoxSmooth ℓ (frozenError i p X) :=
  (BoxSmooth.phase _ _).sub (BoxSmooth.const _ _)

namespace ScalePoint
variable (x : ScalePoint N)

theorem phase_size (hu : x.r * radius x.side p ≤ 1) (i : Fin N) (n : ℕ) :
    x.size n (character (kick i p)) ≤ 3^n := by
  have hf := BoxSmooth.phase (N := N) x.side (kick i p)
  induction n with
  | zero => simp only [size,character_norm,pow_zero,le_refl]
  | succ n ih =>
    rw [size,character_norm,pow_succ]
    refine max_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)) ?_
    simp only [phase_d,fun a ↦ (x.weights_scale hf (Complex.I *
      (component x.side (kick i p) a:ℂ)) n).1,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,← sum_mul]
    have hp := x.hr
    have ht := radius_nonneg x.side p
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (kick_one_sum _ _ _) ih
      (x.size_nn _ _) (by positivity)) hp.le).trans ?_
    linear_combination 3 * 3^n * hu

theorem frozen_size (hu : x.r * radius x.side p ≤ 1) (i : Fin N) (n : ℕ) :
    x.size n (frozenError i p x.pos) ≤ 3^n * (x.r * radius x.side p) := by
  have hf := BoxSmooth.phase x.side (kick i p)
  have hg : BoxSmooth x.side (fun _ : Torus N ↦ character (kick i p) x.pos) :=
    BoxSmooth.const _ _
  have hp := x.hr
  have ht := radius_nonneg x.side p
  cases n with
  | zero =>
    rw [size,frozenError,Pi.sub_apply,sub_self,norm_zero]
    positivity
  | succ n =>
    rw [size,frozenError,Pi.sub_apply,sub_self,norm_zero,pow_succ]
    refine max_le (by positivity) ?_
    simp only [hf.d_sub hg x.hl,axisD_const,sub_zero,phase_d,
      fun a ↦ (x.weights_scale hf (Complex.I * (component x.side (kick i p) a:ℂ)) n).1,
      norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,← sum_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (kick_one_sum _ _ _) (x.phase_size hu i n)
      (x.size_nn _ _) (by positivity)) hp.le).trans_eq ?_
    ring

theorem phase_mark (p : Wave) (i : Fin N) (b : Axis N) (hi : b.1 ≠ i)
    (n : ℕ) : x.mark b n (character (kick i p)) = 0 := by
  have hf := BoxSmooth.phase x.side (kick i p)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mark,phase_d,kick_coord _ _ _ b,ite_eq_right hi,Complex.ofReal_zero,mul_zero,zero_smul]
    simp only [phase_d,fun a ↦ (x.weights_scale hf (Complex.I *
      (component x.side (kick i p) a:ℂ)) n).2 b,ih,mul_zero,sum_const_zero,
      (x.weights_zero (U := (0:FieldFn N)) EventuallyEq.rfl n).1,max_self]

end ScalePoint

end CoulombBEC
