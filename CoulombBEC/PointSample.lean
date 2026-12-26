module

public import CoulombBEC.PositiveKernel
public import CoulombBEC.CountForm

/-!
# Localized square count paid by the sampled short-range potential
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {s : Finset Wave} {c : Wave → ℝ}
  {F U : FieldFn N} {f : Amp N} {dU : Axis N → FieldFn N}

def chargePlus (ℓ : ℝ) (i : Fin N) (X : Torus N) :=
  chargeValue ℓ i X + ∑' p, shortHeat ℓ 1 p

def weightedCount (ℓ : ℝ) (s : Finset Wave) (c : Wave → ℝ) (X : Torus N) :=
  ∑ i, chargePlus ℓ i X * ‖trigSum s (kick i) c X‖^2

theorem chargePlus_nn (hℓ : 0 < ℓ) (i : Fin N) (X : Torus N) : 0 ≤ chargePlus ℓ i X :=
  add_nonneg (chargeValue_nn hℓ i X) (tsum_nonneg fun p ↦
    (div_nonneg (profileW_pos _ _).le (by norm_num)).trans (shortHeat_comp hℓ p).1)

theorem weighted_cont (hℓ : 0 < ℓ) (s : Finset Wave) (c : Wave → ℝ) :
    Continuous (weightedCount (N := N) ℓ s c) :=
  continuous_finsetSum _ fun i _ ↦ ((continuous_chargeValue hℓ i).add continuous_const).mul
    ((trig_observable ℓ s (kick i) c).cont.1.norm.pow _)

theorem weighted_nn (hℓ : 0 < ℓ) (s : Finset Wave) (c : Wave → ℝ) (X : Torus N) :
    0 ≤ weightedCount ℓ s c X := sum_nonneg fun i _ ↦
  mul_nonneg (chargePlus_nn hℓ i X) (sq_nonneg _)

theorem weighted_total (hℓ : 0 < ℓ) (hF : RealWave F f) (hu : Observable ℓ U dU)
    {v : Fin N → Amp N} (hv : ∀ i, Domain ℓ (v i))
    (hw : ∀ i, RealWave (fun X ↦ trigSum s (kick i) c X * (U X * F X)) (v i)) :
    expect F (fun X ↦ weightedCount ℓ s c X * ‖U X‖^2) =
      (∑ i, sampledCharge ℓ i (v i)) + (∑' p, shortHeat ℓ 1 p) * ∑ i, mass (v i) := by
  let L (i : Fin N) (X : Torus N) := chargePlus ℓ i X * ‖trigSum s (kick i) c X‖^2 * ‖U X‖^2
  have he (i) : expect F (L i) =
      sampledCharge ℓ i (v i) + (∑' p, shortHeat ℓ 1 p) * mass (v i) := by
    rw [← (hw i).charge_expect hℓ (hv i),← (hw i).mass_eq,← expect_const,
      ← expect_add (hw i).lp (continuous_chargeValue hℓ i) continuous_const]
    simp only [expect,L,chargePlus,norm_mul,mul_pow,mul_assoc]
  have hL (i) (_ : i ∈ univ) : Continuous (L i) :=
    (((continuous_chargeValue hℓ i).add continuous_const).mul
      ((trig_observable ℓ s (kick i) c).cont.1.norm.pow _)).mul (hu.cont.1.norm.pow _)
  simp only [weightedCount,sum_mul]
  rw [expect_sum hF.lp _ hL,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ he i

theorem weighted_square (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hF : RealWave F f)
    (hu : Observable ℓ U dU) (s : Finset Wave) (c : Wave → ℝ) :
    expect F (fun X ↦ softCount s c X ^ 2 * ‖U X‖^2) ≤
      4 * sampleCost ℓ s c * expect F (fun X ↦ weightedCount ℓ s c X * ‖U X‖^2) := by
  obtain ⟨w,hw,hw'⟩ := hu.real_wave hf hF
  choose v hv hv' using fun i : Fin N ↦ (trig_observable ℓ s (kick i) c).real_wave hw hw'
  have he : expect F (fun X ↦ softCount s c X ^ 2 * ‖U X‖^2) =
      mass (∑ p ∈ s, c p • synth v p) := by
    rw [← (count_wave hv').mass_eq]
    simp only [normSq,expect,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_assoc]
  rw [he,weighted_total hℓ hF hu hv hv']
  exact (sample_total hv s c).trans ((mul_le_mul_of_nonneg_left
    (charge_synthesis hℓ hv s) (sampleCost_nn _ _ _)).trans_eq (by ring))

end CoulombBEC
