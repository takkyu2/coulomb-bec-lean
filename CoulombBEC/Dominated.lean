module

public import CoulombBEC.TiltBound

/-!
# Strong dominated convergence for the regularized logarithmic derivative
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {L : ShiftLine N} {F G H U : FieldFn N}
    {A B : ℝ → FieldFn N}

theorem Strong.dominated {M : Torus N → ℝ}
    (ha : ∀ t, AEStronglyMeasurable (A t) volume) (hf : MemLp F 2 volume)
    (hm : Integrable (fun X ↦ M X ^ 2) volume) (hu : ∀ t, ∀ᵐ X, ‖A t X‖ ≤ M X)
    (hc : ∀ᵐ X, Tendsto (fun t ↦ A t X) (𝓝[>] 0) (𝓝 (F X))) :
    Strong A F := by
  have hi (t : ℝ) : MemLp (A t) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (ha t)).mpr (hm.mono_nonneg
      ((ha t).norm.pow _) (ae_of_all _ fun _ ↦ sq_nonneg _) ?_)
    exact (hu t).mono fun _ hx ↦ pow_le_pow_left₀ (norm_nonneg _) hx _
  refine Strong.from_sq hi hf ?_
  let f := fun t X ↦ ‖A t X - F X‖^2
  have hu' t : ∀ᵐ X, ‖f t X‖ ≤ 2 * (M X ^ 2 + ‖F X‖ ^ 2) := by
    filter_upwards [hu t] with X hx
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _).trans
      ((sq_sum_bound _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) hx _) le_rfl) zero_le_two))
  have hx : ∀ᵐ X, Tendsto (fun t ↦ f t X) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    filter_upwards [hc] with X hX
    simpa [f] using (hX.sub_const (F X)).norm.pow 2
  simpa only [normSq,integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (F := f) (f := fun _ ↦ 0)
      (fun X ↦ 2*(M X^2+‖F X‖^2)) (Eventually.of_forall fun t ↦
        (normSq_int ((hi t).sub hf)).aestronglyMeasurable)
      (Eventually.of_forall hu') ((hm.add (normSq_int hf)).const_mul 2) hx

theorem Transverse.meas (h : Transverse F G) (t : ℝ) :
    AEStronglyMeasurable (quotientField F G t) volume :=
  h.g.aestronglyMeasurable.div₀ (h.f.add (h.g.const_mul (t:ℂ))).aestronglyMeasurable

theorem Transverse.multiply (h : Transverse F G) (hu : MemLp U 2 volume)
    (hm : MemLp (fun X ↦ G X/F X*U X) 2 volume) :
    Strong (fun t X ↦ quotientField F G t X * U X) (fun X ↦ G X/F X*U X) := by
  refine Strong.dominated (fun t ↦ (h.meas t).mul hu.aestronglyMeasurable) hm
    (M := fun X ↦ ‖G X/F X*U X‖) (normSq_int hm) ?_ ?_
  · intro t
    filter_upwards [h.dominate t] with X hx
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _)
  exact h.cont.mono fun X hx ↦ hx.mul_const (U X)

theorem Transverse.adjoint (h : Transverse F G) (hu : MemLp U 2 volume)
    (hm : MemLp (fun X ↦ G X/F X*U X) 2 volume) :
    Strong (fun t X ↦ conj (quotientField F G t X) * U X) (fun X ↦ -(G X/F X*U X)) := by
  refine Strong.dominated (fun t ↦ (Complex.continuous_conj.comp_aestronglyMeasurable
    (h.meas t)).mul hu.aestronglyMeasurable) hm.neg
    (M := fun X ↦ ‖G X/F X*U X‖) (normSq_int hm) ?_ ?_
  · intro t
    filter_upwards [h.dominate t] with X hx
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _)
  filter_upwards [h.cont,h.re,h.im] with X hx hr hi
  simpa only [Function.comp_apply,map_div₀,hr,hi,neg_div,neg_mul] using
    (Complex.continuous_conj.continuousAt.tendsto.comp hx).mul_const (U X)

theorem Transverse.small (h : Transverse F G) (hu : MemLp U 2 volume) :
    Strong (fun t X ↦ quotientField F G t X * (t:ℂ) * U X) (fun _ ↦ 0) := by
  refine Strong.dominated (fun t ↦ ((h.meas t).mul aestronglyMeasurable_const).mul
    hu.aestronglyMeasurable) (MemLp.zero ..) (M := fun X ↦ ‖U X‖) (normSq_int hu) ?_ ?_
  · intro t
    filter_upwards [h.dominate t] with X hx
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  filter_upwards [h.cont] with X hx
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (hx.mul ht.ofReal).mul_const (U X)

end CoulombBEC
