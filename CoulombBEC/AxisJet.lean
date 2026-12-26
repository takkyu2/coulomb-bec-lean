module

public import CoulombBEC.Dominated

/-!
# A bounded coordinate derivative acts on the momentum domain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {a : Axis N} {U V F P : FieldFn N}

def axisLine (ℓ : ℝ) (a : Axis N) : ShiftLine N where
  shift t := displacement ℓ t a
  freq x := component ℓ x a
  phase x t := displacement_phase ℓ t x a

theorem axisLine_zero (ℓ : ℝ) (a : Axis N) : (axisLine ℓ a).shift 0 = 0 := by
  simp [axisLine,displacement]

structure AxisJet (ℓ : ℝ) (a : Axis N) (U V : FieldFn N) : Prop where
  meas : AEStronglyMeasurable U volume
  slope : AEStronglyMeasurable V volume
  bounded : ∃ C : ℝ, ∀ X, ‖U X‖ ≤ C
  smooth : ∃ C : ℝ, ∀ X, ‖V X‖ ≤ C
  diff : ∀ X t, HasDerivAt (fun s ↦ U (X + displacement ℓ s a))
    (Complex.I * V (X + displacement ℓ t a)) t

theorem AxisJet.ess (h : AxisJet ℓ a U V) : ∃ C, Essential U C := by
  obtain ⟨C,hc⟩ := h.bounded
  exact ⟨C,h.meas,ae_of_all _ hc⟩

theorem AxisJet.step (h : AxisJet ℓ a U V) (X : Torus N) :
    Tendsto (fun t ↦ stepQuot (axisLine ℓ a) U t X) (𝓝[>] 0) (𝓝 (V X)) := by
  have ht := (h.diff X 0).tendsto_slope_zero_right
  change Tendsto (fun t : ℝ ↦ t⁻¹ • (U (X+(axisLine ℓ a).shift (0+t)) -
    U (X+(axisLine ℓ a).shift 0))) _ (𝓝 (Complex.I * V (X+(axisLine ℓ a).shift 0))) at ht
  simp only [zero_add,axisLine_zero,add_zero,Complex.real_smul,Complex.ofReal_inv] at ht
  have hm := ht.const_mul Complex.I⁻¹
  rw [inv_mul_cancel_left₀ Complex.I_ne_zero] at hm
  refine hm.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [stepQuot,mul_inv_rev]
  ring

theorem AxisJet.quot_bound (h : AxisJet ℓ a U V) {C : ℝ} (hc : ∀ X, ‖V X‖ ≤ C)
    (t : ℝ) (X : Torus N) : ‖stepQuot (axisLine ℓ a) U t X‖ ≤ C := by
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (h.diff X s).hasDerivWithinAt)
    (fun s _ ↦ by simpa only [norm_mul,Complex.norm_I,one_mul] using
      (hc (X + displacement ℓ s a))) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
  change ‖U (X+(axisLine ℓ a).shift t) - U (X+(axisLine ℓ a).shift 0)‖ ≤ C * ‖t-0‖ at hb
  rw [axisLine_zero,add_zero,sub_zero] at hb
  by_cases ht : t = 0
  · simpa [stepQuot,ht] using (norm_nonneg _).trans (hc X)
  rw [stepQuot,norm_mul,norm_inv,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    inv_mul_le_iff₀ (norm_pos_iff.mpr ht),mul_comm ‖t‖]
  exact hb

theorem AxisJet.product (h : AxisJet ℓ a U V) (hf : Derivative (axisLine ℓ a) F P) :
    Derivative (axisLine ℓ a) (fun X ↦ U X * F X) (fun X ↦ U X * P X + V X * F X) := by
  obtain ⟨_,hu⟩ := h.ess
  obtain ⟨C,hc⟩ := h.smooth
  have hv : Essential V C := ⟨h.slope,ae_of_all _ hc⟩
  have hm (t) : Essential (stepQuot (axisLine ℓ a) U t) C :=
    ⟨aestronglyMeasurable_const.mul ((hu.translate _).meas.sub hu.meas),
      ae_of_all _ (h.quot_bound hc t)⟩
  have ht : Strong (fun t X ↦ stepQuot (axisLine ℓ a) U t X * F X)
      (fun X ↦ V X * F X) := by
    refine Strong.dominated (fun t ↦ ((hm t).lp hf.1).aestronglyMeasurable)
      (hv.lp hf.1) (M := fun X ↦ C * ‖F X‖) ?_ ?_
      (ae_of_all _ fun X ↦ (h.step X).mul_const (F X))
    · simp only [mul_pow]
      exact (normSq_int hf.1).const_mul _
    exact fun t ↦ ae_of_all _ fun X ↦ (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (h.quot_bound hc t X) (norm_nonneg _))
  refine ⟨hu.lp hf.1,((hf.2.mul_translate hu (axisLine ℓ a)).add ht).congr
    (fun t ↦ ae_of_all _ fun X ↦ ?_) EventuallyEq.rfl⟩
  unfold stepQuot
  ring

end CoulombBEC
