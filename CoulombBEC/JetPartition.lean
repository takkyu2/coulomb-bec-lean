module

public import CoulombBEC.JetEnergy

/-!
# Exact partition formula for the ground-state transform
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ι : Type} {s : Finset ι} {w : ι → ℝ}

theorem sq_cross_term (a b c d : ℂ) :
    ‖a*b+c*d‖^2 = ‖a‖^2 * ‖b‖^2 + ‖c‖^2 * ‖d‖^2 + 2 * (conj a * c * (conj b * d)).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem partition_coordinate {v b : ι → ℂ}
    (hm : ∑ i ∈ s, w i * ‖v i‖^2 = 1) (hc : ∑ i ∈ s, (w i:ℂ) * (conj (v i) * b i) = 0)
    (a u : ℂ) :
    ∑ i ∈ s, w i * ‖v i * a + b i * u‖^2 =
      ‖a‖^2 + (∑ i ∈ s, w i * ‖b i‖^2) * ‖u‖^2 := by
  have hz : ∑ i ∈ s, w i * (conj (v i) * b i * (conj a * u)).re = 0 := by
    simp only [← Complex.re_ofReal_mul,← Complex.re_sum,← mul_assoc]
    simp only [← mul_assoc] at hc
    rw [← sum_mul,← sum_mul,hc,zero_mul,zero_mul,Complex.zero_re]
  simp only [sq_cross_term,mul_add,sum_add_distrib,mul_left_comm _ (2:ℝ),← mul_sum,hz,
    mul_zero,add_zero]
  simp only [← mul_assoc,← sum_mul,hm,one_mul]

variable {N : ℕ} {V : ι → FieldFn N} {dV : ι → Axis N → FieldFn N}
    {U F : FieldFn N} {dU : Axis N → FieldFn N} {ℓ C : ℝ}

def productJet (V : FieldFn N) (dV : Axis N → FieldFn N)
    (U : FieldFn N) (dU : Axis N → FieldFn N) (a : Axis N) (X : Torus N) :=
  dV a X * U X + V X * dU a X

theorem partition_energy
    (hm : ∀ X, ∑ i ∈ s, w i * ‖V i X‖^2 = 1)
    (hc : ∀ a X, ∑ i ∈ s, (w i:ℂ) * (conj (V i X) * dV i a X) = 0)
    (U : FieldFn N) (dU : Axis N → FieldFn N) (X : Torus N) :
    ∑ i ∈ s, w i * jetEnergy (productJet (V i) (dV i) U dU) X =
      jetEnergy dU X + (∑ i ∈ s, w i * jetEnergy (dV i) X) * ‖U X‖^2 := by
  have he (a) := partition_coordinate (v := fun i ↦ V i X)
    (b := fun i ↦ dV i a X) (hm X) (hc a X) (dU a X) (U X)
  simp only [jetEnergy,productJet,mul_sum]
  rw [sum_comm,sum_comm (s := s) (t := univ)]
  simp only [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  simpa only [add_comm,sum_mul] using he a

theorem JetBound.partition {H : ι → Torus N → ℝ} {K : Torus N → ℝ}
    (hf : MemLp F 2 volume) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hv : ∀ i ∈ s, Observable ℓ (V i) (dV i))
    (hh : ∀ i ∈ s, Continuous (H i)) (hk : Continuous K)
    (hb : ∀ i ∈ s, JetBound ℓ C F (H i))
    (hm : ∀ X, ∑ i ∈ s, w i * ‖V i X‖^2 = 1)
    (hc : ∀ a X, ∑ i ∈ s, (w i:ℂ) * (conj (V i X) * dV i a X) = 0)
    (he : ∀ X, K X ≤ (∑ i ∈ s, w i * (H i X * ‖V i X‖^2)) -
      C * (∑ i ∈ s, w i * jetEnergy (dV i) X)) :
    JetBound ℓ C F K := by
  intro U dU hu
  let J i := productJet (V i) (dV i) U dU
  let L (i : ι) (X : Torus N) := w i * (H i X * ‖V i X * U X‖^2)
  let R (i : ι) (X : Torus N) := w i * (C * jetEnergy (J i) X)
  have hJ (i) (hi : i ∈ s) : Observable ℓ (fun X ↦ V i X * U X) (J i) :=
    (hv i hi).mul hu
  have hl (i) (hi : i ∈ s) : Continuous (L i) :=
    continuous_const.mul ((hh i hi).mul ((hJ i hi).cont.1.norm.pow _))
  have hr (i) (hi : i ∈ s) : Continuous (R i) :=
    continuous_const.mul (continuous_const.mul (hJ i hi).energy_cont)
  have h1 (i) (hi : i ∈ s) : expect F (L i) ≤ expect F (R i) := by
    unfold L R
    rw [expect_scale,expect_scale,expect_scale]
    exact mul_le_mul_of_nonneg_left (hb i hi (hJ i hi)) (hw i hi)
  have hL : Continuous (fun X ↦ K X * ‖U X‖^2) := hk.mul (hu.cont.1.norm.pow _)
  have hR : Continuous (fun X ↦ C * jetEnergy dU X) := continuous_const.mul hu.energy_cont
  rw [← sub_nonpos,← expect_scale,← expect_sub hf hL hR]
  have hLR : Continuous (fun X ↦ (∑ i ∈ s, L i X) - ∑ i ∈ s, R i X) :=
    (continuous_finsetSum s hl).sub (continuous_finsetSum s hr)
  refine le_trans (expect_mono hf (hL.sub hR) hLR ?_) ?_
  · intro X
    have hl' : ∑ i ∈ s, L i X = (∑ i ∈ s, w i * (H i X * ‖V i X‖^2)) * ‖U X‖^2 := by
      simp only [L,norm_mul,mul_pow,sum_mul,mul_assoc]
    have hr' : ∑ i ∈ s, R i X =
        C * (jetEnergy dU X + (∑ i ∈ s, w i * jetEnergy (dV i) X) * ‖U X‖^2) := by
      rw [← partition_energy hm hc]
      simp only [R,J,mul_sum,mul_left_comm C]
    rw [hl',hr']
    linear_combination mul_le_mul_of_nonneg_right (he X) (sq_nonneg ‖U X‖)
  · rw [expect_sub hf (continuous_finsetSum s hl) (continuous_finsetSum s hr),
      expect_sum hf s hl,expect_sum hf s hr]
    exact sub_nonpos.mpr (sum_le_sum h1)

end CoulombBEC
