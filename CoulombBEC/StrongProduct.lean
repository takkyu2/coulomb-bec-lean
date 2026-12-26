module

public import CoulombBEC.StrongShift

/-!
# Multiplying a difference quotient by a translated bounded function
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {L : ShiftLine N} {F G H U : FieldFn N}
    {A B : ℝ → FieldFn N}

structure Essential (U : FieldFn N) (C : ℝ) : Prop where
  meas : AEStronglyMeasurable U volume
  bound : ∀ᵐ X, ‖U X‖ ≤ C

variable {C : ℝ}

theorem Essential.translate (h : Essential U C) (z : Torus N) :
    Essential (fun X ↦ U (X+z)) C :=
  ⟨h.meas.comp_measurePreserving (measurePreserving_add_right volume z),
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae h.bound⟩

theorem Essential.lp (h : Essential U C) (hf : MemLp F 2 volume) :
    MemLp (fun X ↦ U X * F X) 2 volume :=
  hf.of_le_mul (h.meas.mul hf.aestronglyMeasurable) (c := C)
    (h.bound.mono fun _ hx ↦ (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))

theorem Strong.product {W : ℝ → FieldFn N} (ha : Strong A F) (hb : Strong B F)
    (hw : ∀ t, Essential (W t) C) (hh : Strong (fun t X ↦ W t X * B t X) H) :
    Strong (fun t X ↦ W t X * A t X) H := by
  have ht : Tendsto (fun t ↦ ‖((hw t).lp (ha.seq t)).toLp _ -
      ((hw t).lp (hb.seq t)).toLp _‖) (𝓝[>] 0) (𝓝 0) := by
    have hx := (tendsto_iff_norm_sub_tendsto_zero.mp (ha.conv.sub hb.conv)).const_mul C
    simp only [sub_self,sub_zero,mul_zero] at hx
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hx
    rw [← MemLp.toLp_sub,← MemLp.toLp_sub]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [((hw t).lp (ha.seq t) |>.sub ((hw t).lp (hb.seq t))).coeFn_toLp,
      ((ha.seq t).sub (hb.seq t)).coeFn_toLp,(hw t).bound] with X hx hy hz
    rw [hx,hy]
    simp only [Pi.sub_apply,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  refine ⟨fun t ↦ (hw t).lp (ha.seq t),hh.lim,?_⟩
  have hu := (tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [sub_zero] using ht) :
    Tendsto (fun t ↦ ((hw t).lp (ha.seq t)).toLp _ - ((hw t).lp (hb.seq t)).toLp _)
      (𝓝[>] 0) (𝓝 0))
  simpa using hu.add hh.conv

theorem Strong.mul (ha : Strong A F) (hu : Essential U C) :
    Strong (fun t X ↦ U X * A t X) (fun X ↦ U X * F X) :=
  ha.product (fixed ha.lim) (fun _ ↦ hu) (fixed (hu.lp ha.lim))

theorem Strong.mul_translate (ha : Strong A F) (hu : Essential U C) (L : ShiftLine N) :
    Strong (fun t X ↦ U (X + L.shift t) * A t X) (fun X ↦ U X * F X) :=
  ha.product (strong_translate ha.lim L) (fun t ↦ hu.translate (L.shift t))
    (strong_translate (hu.lp ha.lim) L)

end CoulombBEC
