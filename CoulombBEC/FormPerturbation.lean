module

public import CoulombBEC.Mixture

/-!
# Stability of a lower form bound under an error relative to the kinetic energy
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ ε E C a : ℝ} {W Y Z : Torus N → ℝ}

theorem TestFloor.shift (h : TestFloor ℓ E W) (hl : 0 < ℓ) (r : ℝ) :
    TestFloor ℓ (E+r) (fun X ↦ r + W X) := by
  have hh : TestFloor ℓ (E+r-r) W := by rwa [add_sub_cancel_right]
  exact hh.offset hl

theorem TestFloor.perturb (h : TestFloor ℓ E W) (hl : 0 < ℓ) (hy : Integrable Y volume)
    (he : 0 ≤ ε) (hs : ε ≤ 1) (hc : ∀ X, -C ≤ W X)
    (ha : ∀ F : FieldFn N, BoxSmooth ℓ F →
      expect F W - expect F Y ≤ ε * (a * normSq F + ∫ X, dirDensity ℓ F X)) :
    TestFloor ℓ (E - ε*(E + C + a)) Y := by
  refine ⟨hy,fun F hf ↦ ?_⟩
  have hn : -C * normSq F ≤ expect F W := by
    rw [← expect_const]
    have hv : Continuous (fun X ↦ ‖F X‖^2) := (hf.cont hl).norm.pow 2
    exact integral_mono (int_times_cont (integrable_const _) hv) (int_times_cont h.1 hv)
      (fun X ↦ mul_le_mul_of_nonneg_right (hc X) (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left (h.2 F hf) (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left hn he, ha F hf]

theorem expect_penalty {F : FieldFn N} (hf : BoxSmooth ℓ F) (hl : 0 < ℓ)
    (hw : Integrable W volume) (hz : Continuous Z) :
    expect F (W-Z) = expect F W - expect F Z := by
  have hv : Continuous (fun X ↦ ‖F X‖^2) := (hf.cont hl).norm.pow 2
  simp only [expect,Pi.sub_apply,sub_mul,integral_sub (int_times_cont hw hv)
    (int_times_cont (cont_int hz) hv)]

theorem TestFloor.reduce (h : TestFloor ℓ E W) (he : a ≤ E) : TestFloor ℓ a W :=
  ⟨h.1,fun F hf ↦ (mul_le_mul_of_nonneg_right he (show 0 ≤ normSq F from
    integral_nonneg fun _ ↦ sq_nonneg _)).trans (h.2 F hf)⟩

end CoulombBEC
