module

public import CoulombBEC.RadialCoefficient
public import CoulombBEC.Mixture

/-!
# Convolution and uniqueness of the coefficients on the three-dimensional cell
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant
variable {U V : Site → ℝ} {ℓ R : ℝ} {b : Box}

def siteConv (U V : Site → ℝ) (x : Site) := ∫ z, U z * V (x-z)

theorem siteConv_swap (U V : Site → ℝ) (x : Site) :
    siteConv U V x = siteConv V U x := by
  unfold siteConv
  rw [← integral_sub_left_eq_self (fun z ↦ U z * V (x-z)) volume x]
  simp only [sub_sub_cancel,mul_comm]

theorem siteConv_cont (hu : Integrable U volume) (hv : Continuous V) :
    Continuous (siteConv U V) := by
  obtain ⟨C,hc⟩ := isCompact_univ.bddAbove_image hv.norm.continuousOn
  refine continuous_of_dominated (F:=fun x z ↦ U z * V (x-z)) (fun x ↦
    (int_times_cont hu (hv.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun z ↦ ?_) (hu.norm.mul_const C)
    (ae_of_all _ fun z ↦ continuous_const.mul (hv.comp (continuous_id.sub continuous_const)))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hc (Set.mem_image_of_mem _ (Set.mem_univ _))) (norm_nonneg _)

theorem wave_int (hu : Integrable U volume) (p : Wave) :
    Integrable (fun z ↦ waveFn (-p) z * (U z:ℂ)) volume :=
  hu.ofReal.bdd_mul (waveFn (-p)).continuous.aestronglyMeasurable
    (c:=1) (ae_of_all _ fun z ↦ (wave_norm _ z).le)

theorem siteConv_coeff (hu : Integrable U volume) (hv : Integrable V volume) (p : Wave) :
    siteCoeff (fun x ↦ (siteConv U V x : ℂ)) p =
      siteCoeff (fun x ↦ (U x:ℂ)) p * siteCoeff (fun x ↦ (V x:ℂ)) p := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hi := integral_convolution L (wave_int hu p) (wave_int hv p)
  refine Eq.trans ?_ hi
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change waveFn (-p) x * (↑(siteConv U V x):ℂ) =
    ∫ z, waveFn (-p) z * (U z:ℂ) * (waveFn (-p) (x-z) * (V (x-z):ℂ))
  rw [siteConv,← integral_complex_ofReal,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  change waveFn (-p) x * (↑(U z * V (x-z)):ℂ) = waveFn (-p) z * (U z:ℂ) * (waveFn (-p) (x-z) * (V (x-z):ℂ))
  rw [show waveFn (-p) x = waveFn (-p) z * waveFn (-p) (x-z) by
    rw [← wave_translate,show z + (x-z) = x by abel],Complex.ofReal_mul]
  ring

open UnitAddTorus in
theorem site_unique {u v : Site → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (he : ∀ p, siteCoeff u p = siteCoeff v p) : u =ᵐ[volume] v := by
  have hh : hu.toLp u = hv.toLp v := by
    apply mFourierBasis.repr.injective
    ext p
    rw [mFourierBasis_repr,mFourierBasis_repr]
    change siteCoeff (hu.toLp u) p = siteCoeff (hv.toLp v) p
    refine Eq.trans ?_ ((he p).trans ?_)
    · exact integral_congr_ae (hu.coeFn_toLp.mono fun _ hx ↦ congrArg (_ * ·) hx)
    · exact integral_congr_ae (hv.coeFn_toLp.symm.mono fun _ hx ↦ congrArg (_ * ·) hx)
  exact hu.coeFn_toLp.symm.trans (hh.symm ▸ hv.coeFn_toLp)

end CoulombBEC
