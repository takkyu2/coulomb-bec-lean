module

public import CoulombBEC.WindowLow
public import CoulombBEC.WaveSize

/-!
# Continuity bound independent of the probability window and its translation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

variable {μ : Measure Site} [IsProbabilityMeasure μ] {G H : FieldFn N}

theorem cost_cap (μ : Measure Site) [IsProbabilityMeasure μ] (r : Site) (k : Wave) :
    windowCost μ r k ≤ 4 := by
  have hu : ‖waveFn k r - 1‖ ≤ 2 :=
    (norm_sub_le ..).trans_eq (by rw [wave_norm,norm_one]; norm_num)
  have hv : ‖windowHat μ k‖ ≤ 1 :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun z ↦ (wave_norm k z).le)).trans_eq (by simp)
  rw [windowCost]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by positivity)).trans_eq (by norm_num)

theorem coeff_sum (h : MemLp G 2 volume) (r : Site) (i : Fin N) :
    HasSum (fun k ↦ windowCost μ r (k i) * ‖fc G k‖^2) (normSq (windowChange μ G r i)) := by
  have ha := windowAverage_lp (μ:=μ) h i
  have hh : MemLp (windowChange μ G r i) 2 volume := (translate_norm ha (place i r)).sub ha
  refine (fourier_mass hh).congr_fun fun k ↦ ?_
  rw [show windowChange μ G r i = (fun X ↦ windowAverage μ G i (X + place i r) -
      windowAverage μ G i X) from rfl,fc_difference ha,character_place,window_fc h,
    windowCost,norm_mul,norm_mul,mul_pow,mul_pow]
  ring

theorem coeff_error {a b : ℂ} {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 4) :
    s * ‖a‖^2 ≤ 2*(s * ‖b‖^2) + 8 * ‖b-a‖^2 := by
  have ha : ‖a‖ ≤ ‖b‖ + ‖b-a‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le b (b-a)
  have hb : ‖a‖^2 ≤ 2*(‖b‖^2 + ‖b-a‖^2) := by
    nlinarith only [sq_nonneg (‖b‖ - ‖b-a‖),pow_le_pow_left₀ (norm_nonneg _) ha 2]
  linarith only [mul_le_mul_of_nonneg_left hb hs, mul_le_mul_of_nonneg_right hu (sq_nonneg ‖b-a‖)]

theorem window_stable (h : MemLp G 2 volume) (hf : MemLp H 2 volume)
    (μ : Measure Site) [IsProbabilityMeasure μ] (r : Site) :
    windowTransfer μ G r ≤ 2*windowTransfer μ H r + N*(8*waveSize (H-G)^2) := by
  rw [windowTransfer,windowTransfer,waveSize_sq,mul_sum,
    show (N:ℝ)*(8*normSq (H-G)) = ∑ _i : Fin N, 8*normSq (H-G) by simp,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ hasSum_le (fun k ↦ ?_) (coeff_sum h r i)
    (((coeff_sum hf r i).mul_left 2).add ((fourier_mass (hf.sub h)).mul_left 8))
  rw [show fc (H-G) k = fc H k - fc G k from fc_sub hf h k]
  exact coeff_error (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (cost_cap μ r _)

end Fluct

end CoulombBEC
