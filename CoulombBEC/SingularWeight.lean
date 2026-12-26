module

public import CoulombBEC.SingleHardy
public import CoulombBEC.FluxForm

/-!
# Integrable weights for taking point-charge limits on the labelled graph
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {F G : FieldFn N} {f : Amp N} {q : Torus N → ℝ}

def collisionWeight (ℓ : ℝ) (X : Torus N) :=
  1 + ∑ i, ∑ j ∈ univ.erase i, ballKernel ℓ (ℓ/4) 0 (relativeSite i j X)

theorem collisionWeight_ge (ℓ : ℝ) (X : Torus N) : 1 ≤ collisionWeight ℓ X :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ballKernel_nn _ _ _ _)

theorem collisionWeight_meas (ℓ : ℝ) : Measurable (collisionWeight (N := N) ℓ) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun i _ ↦
    incident_meas (ballKernel_meas ℓ (ℓ/4) 0) i)

def WeightedLp (ℓ : ℝ) (F : FieldFn N) :=
  Integrable (fun X ↦ collisionWeight ℓ X * ‖F X‖^2) volume

theorem weighted_H1 (hl : 0 < ℓ) (hf : MemLp F 2 volume) {P : Axis N → FieldFn N}
    (hd : ∀ i, Derivative (axisLine ℓ i) F (P i)) :
    WeightedLp ℓ F := by
  have hr : 0 < ℓ/4 := by positivity
  have hs : ℓ/4 < ℓ/2 := by linarith
  unfold WeightedLp collisionWeight
  simp only [add_mul,one_mul,sum_mul]
  exact (normSq_int hf).add (integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j hj ↦ (single_hardy hl hr hs (ne_of_mem_erase hj).symm
      (P := fun a ↦ P (i,a)) (fun a ↦ hd (i,a))).1)

theorem WaveFrame.weighted (A : WaveFrame ℓ f) (hl : 0 < ℓ) : WeightedLp ℓ A.val :=
  weighted_H1 hl A.base.lp A.diff

theorem WaveFrame.weighted_D (A : WaveFrame ℓ f) (hl : 0 < ℓ) (a : Axis N) :
    WeightedLp ℓ (A.D a) := weighted_H1 hl (A.first a).lp (A.diff2 a)

theorem WeightedLp.cross (hf : WeightedLp ℓ F) (hg : WeightedLp ℓ G)
    (hm : MemLp F 2 volume) (hn : MemLp G 2 volume) :
    Integrable (fun X ↦ collisionWeight ℓ X * (‖F X‖*‖G X‖)) volume := by
  refine (Integrable.add hf hg).mono_nonneg (collisionWeight_meas ℓ |>.aestronglyMeasurable.mul
    (hm.aestronglyMeasurable.norm.mul hn.aestronglyMeasurable.norm)) ?_ ?_
  · exact ae_of_all _ fun X ↦ mul_nonneg (zero_le_one.trans (collisionWeight_ge _ _)) (by positivity)
  exact ae_of_all _ fun X ↦ by
    rw [Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖F X‖-‖G X‖)])
      (zero_le_one.trans (collisionWeight_ge _ _))

theorem WaveFrame.rel_cross {b : Box} {ψ z : Amp b.N} (A : WaveFrame b.side ψ)
    (B : WaveFrame b.side z) (a : Axis b.N) (h : Ground b ψ) (hz : Domain b.side z) :
    Integrable (fun X ↦ collisionWeight b.side X * (‖A.rel B a X‖ * ‖A.val X‖)) volume := by
  have hr := (A.rel_form B h hz).1 a
  have h₁ := (B.weighted_D b.side_pos a).cross (A.weighted b.side_pos) (B.first a).lp A.base.lp
  have h₂ := (A.weighted_D b.side_pos a).cross (B.weighted b.side_pos) (A.first a).lp B.base.lp
  refine (h₁.add h₂).mono_nonneg ((collisionWeight_meas b.side).aestronglyMeasurable.mul
    (hr.aestronglyMeasurable.norm.mul A.base.lp.aestronglyMeasurable.norm))
    (ae_of_all _ fun _ ↦ mul_nonneg (zero_le_one.trans (collisionWeight_ge _ _)) (by positivity)) ?_
  filter_upwards [h.nonvanishing A.base] with X hn
  rw [Pi.add_apply,← mul_add,rel,relativeGrad]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (collisionWeight_ge _ _))
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans (le_of_eq ?_)
  rw [add_mul,norm_mul,norm_div]
  have := norm_ne_zero_iff.mpr hn
  field_simp

end CoulombBEC
