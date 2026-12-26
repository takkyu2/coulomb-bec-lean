module

public import CoulombBEC.LossMass

/-!
# Nonnegative normalized spatial averages and the action of a second convolution
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant
variable {U V : Site → ℝ} {ℓ R : ℝ} {b : Box}

structure SitePDF (U : Site → ℝ) : Prop where
  cont : Continuous U
  nn : ∀ z, 0 ≤ U z
  mass : (∫ z, U z) = 1

theorem smear_pdf (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) : SitePDF (cloudPDF ℓ R) :=
  ⟨cloudPDF_cont hr ℓ,fun z ↦ mul_nonneg (pow_pos hl _).le (smear_bounds hr ℓ z).1,
    cloudPDF_total hl hr hs⟩

variable {W : Site → ℝ}

theorem SitePDF.integrable (h : SitePDF V) : Integrable V volume := cont_int h.cont

theorem SitePDF.const (h : SitePDF V) (c : ℝ) (x : Site) :
    siteConv (fun _ ↦ c) V x = c := by
  unfold siteConv
  rw [integral_const_mul,integral_sub_left_eq_self,h.mass,mul_one]

theorem SitePDF.transfer (h : SitePDF V) (x : Site) (hu : Integrable U volume) :
    Integrable (fun z ↦ U z * V (x-z)) volume :=
  int_times_cont hu (show Continuous (fun z ↦ V (x-z)) from
    h.cont.comp (continuous_const.sub continuous_id))

theorem SitePDF.mono (h : SitePDF V) (hu : Integrable U volume) (hw : Integrable W volume)
    (hle : U ≤ᵐ[volume] W) (x : Site) :
    siteConv U V x ≤ siteConv W V x :=
  integral_mono_ae (h.transfer x hu) (h.transfer x hw)
    (hle.mono fun _ hz ↦ mul_le_mul_of_nonneg_right hz (h.nn _))

theorem SitePDF.abs_le (h : SitePDF V) (hu : Integrable U volume)
    {C : ℝ} (hb : ∀ x, |U x| ≤ C) (x : Site) : |siteConv U V x| ≤ C := by
  refine le_trans ?_ (h.const C x).le
  unfold siteConv
  refine (abs_integral_le_integral_abs).trans
    (integral_mono (h.transfer x hu).abs (h.transfer x (integrable_const C)) fun z ↦ ?_)
  simp only [abs_mul,abs_of_nonneg (h.nn _)]
  exact mul_le_mul_of_nonneg_right (hb z) (h.nn _)

theorem siteConv_order (hu : Integrable U volume) (hv : Continuous V) (hw : Continuous W) :
    siteConv (siteConv U V) W = siteConv (siteConv U W) V := by
  funext x
  have : SecondCountableTopology Site := inferInstanceAs (SecondCountableTopology (Fin 3 → UnitAddCircle))
  have : BorelSpace Site := inferInstance
  let f := fun y z ↦ U z * V (y-z) * W (x-y)
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    exact int_times_cont (int_times_cont (hu.comp_snd volume)
      (hv.comp (continuous_fst.sub continuous_snd))) (hw.comp (continuous_const.sub continuous_fst))
  let g := fun y z ↦ U z * W (y-z) * V (x-y)
  have hj : Integrable (Function.uncurry g) (volume.prod volume) := by
    exact int_times_cont (int_times_cont (hu.comp_snd volume)
      (hw.comp (continuous_fst.sub continuous_snd))) (hv.comp (continuous_const.sub continuous_fst))
  simp only [siteConv,← integral_mul_const]
  refine (integral_integral_swap hi).trans (Eq.trans ?_ (integral_integral_swap hj).symm)
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  change (∫ y, f y z) = ∫ y, g y z
  rw [← integral_sub_left_eq_self (fun y ↦ g y z) volume (x+z)]
  simp only [g,f,show ∀ y, x+z-y-z = x-y from fun y ↦ by abel,
    show ∀ y, x-(x+z-y) = y-z from fun y ↦ by abel,mul_right_comm (U z)]

end CoulombBEC
