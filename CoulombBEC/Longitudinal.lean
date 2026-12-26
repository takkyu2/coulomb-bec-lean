module

public import CoulombBEC.QuadraticIBP

/-!
# Longitudinal derivatives and their directional form bound
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

def parallelLine (ℓ : ℝ) (i : Fin N) (p : Wave) : ShiftLine N where
  shift t := place i (fun a ↦ ((((p a : ℝ) * mesh ℓ) * t / ℓ : ℝ) : UnitAddCircle))
  freq x := twiceDot ℓ p (x i)/2
  phase x t := by
    rw [character_place,wave_product,twiceDot]
    simp only [fourier_coe_apply]
    rw [← Complex.exp_sum,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_mul,
      Complex.ofReal_sum,mul_sum]
    congr 1
    refine sum_congr rfl fun a _ ↦ ?_
    unfold mesh
    push_cast
    ring

def longitudinal (ℓ : ℝ) (i : Fin N) (p : Wave) (f : Amp N) :=
  slopeAmp (parallelLine ℓ i p) f

theorem longitudinal_eq (ℓ : ℝ) (i : Fin N) (p : Wave) (f : Amp N) (x : Config N) :
    longitudinal ℓ i p f x = twiceDot ℓ p (x i)/2 * f x := rfl

theorem longitudinal_bound (ℓ : ℝ) (i : Fin N) (p : Wave) (f : Amp N) (x : Config N) :
    longitudinal ℓ i p f x ^2 ≤ energy ℓ p * (energy ℓ (x i) * f x ^ 2) := by
  rw [longitudinal_eq,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [twiceDot_bound ℓ p (x i)]) (sq_nonneg _)

theorem Domain.long_sq (hf : Domain ℓ f) (i : Fin N) (p : Wave) :
    Square (longitudinal ℓ i p f) :=
  ((hf.label_kinetic i).summable.mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (longitudinal_bound ℓ i p f)

theorem Domain.long_mass (hf : Domain ℓ f) (i : Fin N) (p : Wave) :
    mass (longitudinal ℓ i p f) ≤ energy ℓ p * labelKinetic ℓ i f :=
  ((hf.long_sq i p).tsum_le_tsum (longitudinal_bound ℓ i p f)
    ((hf.label_kinetic i).summable.mul_left _)).trans_eq
      ((hf.label_kinetic i).mul_left _).tsum_eq

end CoulombBEC
