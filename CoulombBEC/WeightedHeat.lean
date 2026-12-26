module

public import CoulombBEC.HeatIntegration

/-!
# Integrated dissipative identity for arbitrary static weights
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {F : FieldFn N} {U : Torus N → ℝ}

theorem wavePair_realpart {G H : FieldFn N} (hg : MemLp G 2 volume) (hh : MemLp H 2 volume) :
    (wavePair G H).re = (∫ X, (conj (G X)*H X).re) :=
  (integral_re ((conjugate_lp hg).integrable_mul hh)).symm

theorem weight_direction (hu : BoxSmooth ℓ U) (hf : BoxSmooth ℓ F) (hl : 0 < ℓ) (a : Axis N) :
    (wavePair (weightedWave U (weightedWave U F))
      (axisD ℓ a (axisD ℓ a F))).re =
      expect (weightedWave U F) (fun X ↦ (axisD ℓ a U X)^2) -
        (∫ X, ‖axisD ℓ a (weightedWave U F) X‖^2) := by
  have hk := hu.weight hf
  have hd := hu.weight hk
  have hi : Continuous (fun X ↦ ‖axisD ℓ a (weightedWave U F) X‖^2) :=
    ((hk.d a).cont hl).norm.pow 2
  have hq := expect_int (x:=fun X ↦ axisD ℓ a U X ^ 2) (hk.form_domain hl).1
    (((hu.d a).cont hl).pow 2)
  erw [hd.coordinate_ibp (hf.d a) hl,Complex.neg_re,wavePair_realpart
    ((hd.d a).form_domain hl).1 ((hf.d a).form_domain hl).1,expect]
  erw [← integral_sub hq (cont_int hi),← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  dsimp only
  rw [hu.d_weight hk hl,hu.d_weight hf hl]
  simp only [weightedWave,expWeight,complexifyField,Pi.mul_apply,Function.comp_apply]
  rw [weight_square,neg_sub]

theorem weighted_laplace (hu : BoxSmooth ℓ U) (hf : BoxSmooth ℓ F) (hl : 0 < ℓ) :
    (∫ X, (conj (weightedWave U F X) * weightedWave U (boxLaplace ℓ F) X).re) =
      expect (weightedWave U F) (realDir ℓ U) - ∫ X, dirDensity ℓ (weightedWave U F) X := by
  have hk := hu.weight hf
  have hd := hu.weight hk
  have hs (a : Axis N) (_ : a ∈ univ) := (((hf.d a).d a).form_domain hl).1
  have he := wavePair_sum (hd.form_domain hl).1 hs
  simp only [← Finset.sum_apply] at he
  have hw : wavePair (weightedWave U (weightedWave U F)) (boxLaplace ℓ F) =
      wavePair (weightedWave U F) (weightedWave U (boxLaplace ℓ F)) := by
    exact integral_congr_ae (ae_of_all _ fun X ↦ by
      simp only [weightedWave,Pi.mul_apply,expWeight,complexifyField,map_mul,Complex.conj_ofReal]
      ring)
  have hs' : BoxSmooth ℓ (boxLaplace ℓ F) := BoxSmooth.sum fun a _ ↦ (hf.d a).d a
  rw [← wavePair_realpart (hk.form_domain hl).1 ((hu.weight hs').form_domain hl).1,
    ← hw,boxLaplace,he,Complex.re_sum]
  simp only [weight_direction hu hf hl,sum_sub_distrib,dirDensity]
  erw [expect_sum (hk.form_domain hl).1 _ (fun a _ ↦ ((hu.d a).cont hl).pow 2),
    integral_finsetSum _ (fun a _ ↦ cont_int (((hk.d a).cont hl).norm.pow 2))]
  rfl

end CoulombBEC
