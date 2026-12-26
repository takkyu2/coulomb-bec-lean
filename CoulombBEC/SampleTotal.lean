module

public import CoulombBEC.ChargeObservable
public import CoulombBEC.TraceDual

/-!
# Fourier synthesis for the square of a local particle count
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {F : FieldFn N} {f : Amp N} {v : Fin N → Amp N}
    {s : Finset Wave} {c : Wave → ℝ}

def sampleCost (ℓ : ℝ) (s : Finset Wave) (c : Wave → ℝ) :=
  ∑ p ∈ s, c p ^ 2 / profileW ℓ p

theorem sampleCost_nn (ℓ : ℝ) (s : Finset Wave) (c : Wave → ℝ) :
    0 ≤ sampleCost ℓ s c := sum_nonneg fun _ _ ↦ div_nonneg
      (sq_nonneg _) (profileW_pos _ _).le

theorem weighted_sample_sq (ℓ : ℝ) (s : Finset Wave) (c x : Wave → ℝ) :
    (∑ p ∈ s, c p * x p)^2 ≤ sampleCost ℓ s c *
        ∑ p ∈ s, profileW ℓ p * x p ^ 2 := by
  have hw (p) := profileW_pos ℓ p
  have he (p) : c p * x p = c p / Real.sqrt (profileW ℓ p) *
      (Real.sqrt (profileW ℓ p) * x p) := by
    have := Real.sqrt_pos.mpr (hw p)
    field_simp
  rw [sum_congr rfl (fun p _ ↦ he p)]
  refine (sum_mul_sq_le_sq_mul_sq s _ _).trans_eq ?_
  simp only [div_pow,mul_pow,Real.sq_sqrt (hw _).le,sampleCost]

theorem sample_total (hv : ∀ i, Domain ℓ (v i)) (s : Finset Wave) (c : Wave → ℝ) :
    mass (∑ p ∈ s, c p • synth v p) ≤ sampleCost ℓ s c *
      ∑ p ∈ s, profileW ℓ p * mass (synth v p) := by
  have hd := Domain.sum s (fun p _ ↦ (synth_domain hv p).scalar (c p))
  have hs (p) (_ : p ∈ s) := ((synth_domain hv p).1.mul_left (profileW ℓ p))
  simp only [mass,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs,← tsum_mul_left]
  refine hd.1.tsum_le_tsum ?_ ((summable_sum hs).mul_left _)
  intro x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact weighted_sample_sq ℓ s c (fun p ↦ synth v p x)

def softCount (s : Finset Wave) (c : Wave → ℝ) (X : Torus N) :=
  ∑ i, ‖trigSum s (kick i) c X‖^2

theorem count_cont (s : Finset Wave) (c : Wave → ℝ) :
    Continuous (softCount (N := N) s c) :=
  continuous_finsetSum _ fun i _ ↦ (trig_observable 1 s (kick i) c).cont.1.norm.pow _

theorem count_nn (s : Finset Wave) (c : Wave → ℝ) (X : Torus N) :
    0 ≤ softCount s c X := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem count_wave (hw : ∀ i, RealWave (fun X ↦ trigSum s (kick i) c X * F X) (v i)) :
    RealWave (fun X ↦ (softCount s c X : ℂ) * F X) (∑ p ∈ s, c p • synth v p) := by
  have he (p : Wave) : RealWave (fun X ↦ ∑ i, character (- -kick i p) X *
      (trigSum s (kick i) c X * F X)) (synth v p) :=
    RealWave.sum univ fun i _ ↦ (hw i).move _
  have hh := RealWave.sum s fun p _ ↦ (he p).scale (c p)
  convert hh using 1
  funext X
  simp only [softCount,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul',
    mul_sum,sum_mul]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [trigSum,map_sum,map_mul,Complex.conj_ofReal,← character_neg,sum_mul,mul_assoc]

end CoulombBEC
