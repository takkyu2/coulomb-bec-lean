module

public import CoulombBEC.ChargeLimit
public import CoulombBEC.Fields

/-!
# A continuous position representative of the short-heat charge
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {F : FieldFn N} {f : Amp N}

theorem RealWave.corr_character (h : RealWave F f) (hf : Domain ℓ f) (v : Config N) :
    expect F (fun X ↦ (character (-v) X).re) = corr f f v := by
  have hh := RealWave.pairing_eq (U := fun _ ↦ 1) (V := fun X ↦ character (-v) X) h.lp
    continuous_const (character _).continuous hf (hf.move v) (by simpa using h) (h.move v)
  simpa only [pairing,map_one,one_mul,corr_dot] using hh

def edgeValue (ℓ : ℝ) (i j : Fin N) (X : Torus N) :=
  ∑' p, shortHeat ℓ 1 p * (character (-transfer i j p) X).re

def chargeValue (ℓ : ℝ) (i : Fin N) (X : Torus N) :=
  ∑ j, if i = j then 0 else edgeValue ℓ i j X

theorem edgeValue_bound (ℓ : ℝ) (i j : Fin N) (p : Wave) (X : Torus N) :
    ‖shortHeat ℓ 1 p * (character (-transfer i j p) X).re‖ ≤ |shortHeat ℓ 1 p| := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans_eq
    (character_norm _ _))

theorem continuous_edgeValue (hℓ : 0 < ℓ) (i j : Fin N) : Continuous (edgeValue ℓ i j) :=
  continuous_tsum (fun _ ↦ continuous_const.mul (Complex.continuous_re.comp
    (character _).continuous)) (short_sum hℓ).abs (edgeValue_bound ℓ i j)

theorem continuous_chargeValue (hℓ : 0 < ℓ) (i : Fin N) : Continuous (chargeValue ℓ i) := by
  refine continuous_finsetSum _ fun j _ ↦ ?_
  by_cases hij : i = j
  · simp only [ite_eq_left hij]; exact continuous_const
  · simpa only [ite_eq_right hij] using continuous_edgeValue hℓ i j

theorem RealWave.edge_expect (h : RealWave F f) (hℓ : 0 < ℓ) (hf : Domain ℓ f)
    (i j : Fin N) : expect F (edgeValue ℓ i j) =
      ∑' p, shortHeat ℓ 1 p * corr f f (transfer i j p) := by
  let G (p : Wave) (X : Torus N) :=
    shortHeat ℓ 1 p * (character (-transfer i j p) X).re * ‖F X‖^2
  have hi (p) : Integrable (G p) volume := expect_int h.lp
    (continuous_const.mul (Complex.continuous_re.comp (character _).continuous))
  have hs : Summable (fun p ↦ ∫ X, ‖G p X‖) := by
    refine ((short_sum hℓ).abs.mul_right (normSq F)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [normSq,← integral_const_mul]
    refine integral_mono (hi p).norm ((normSq_int h.lp).const_mul _) fun X ↦ ?_
    rw [show G p X = _ * ‖F X‖^2 from rfl,_root_.norm_mul,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (edgeValue_bound ℓ i j p X) (sq_nonneg _)
  have he := integral_tsum_of_summable_integral_norm hi hs
  refine Eq.trans ?_ (he.symm.trans ?_)
  · simp only [G,← tsum_mul_right,expect,edgeValue]
  · refine tsum_congr fun p ↦ ?_
    rw [← h.corr_character hf]
    simp [G,expect,mul_assoc,integral_const_mul]

theorem RealWave.charge_expect (h : RealWave F f) (hℓ : 0 < ℓ) (hf : Domain ℓ f)
    (i : Fin N) : expect F (chargeValue ℓ i) = sampledCharge ℓ i f := by
  unfold sampledCharge chargeValue
  rw [expect_sum h.lp]
  · refine sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij,expect]
    · simp only [ite_eq_right hij,h.edge_expect hℓ hf]
  · intro j _
    split_ifs <;> first | exact continuous_edgeValue hℓ i j | exact continuous_const

end CoulombBEC
