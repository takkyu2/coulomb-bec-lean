module

public import CoulombBEC.SiteHeat
public import CoulombBEC.FreeGaussian
public import CoulombBEC.FieldAmplitude

/-!
# Integral identity for all continuous tests on one site
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open UnitAddTorus Real
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {w : α → ℝ}
  {τ : α → Site} {ℓ s : ℝ}

theorem siteTest_int (hw : Integrable w μ) (hτ : Measurable τ) (f : C(Site,ℂ)) :
    Integrable (fun x ↦ (w x:ℂ) * f (τ x)) μ :=
  hw.ofReal.mul_bdd (f.continuous.measurable.comp hτ).aestronglyMeasurable
    (ae_of_all _ fun x ↦ f.norm_coe_le_norm (τ x))

def siteTest (hw : Integrable w μ) (hτ : Measurable τ) : C(Site,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, (w x:ℂ) * f (τ x) ∂μ
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply,mul_add,
          integral_add (siteTest_int hw hτ f) (siteTest_int hw hτ g)]
      map_smul' := by
        intro c f
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_left_comm _ c,integral_const_mul] }
    (∫ x, ‖w x‖ ∂μ) (by
      intro f
      change ‖∫ x, (w x:ℂ) * f (τ x) ∂μ‖ ≤ _
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le (hw.norm.mul_const _)
      exact ae_of_all _ fun x ↦ by
        rw [norm_mul,Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))

theorem siteHeat_pushC (hl : 0 < ℓ) (hs : 0 < s) (f : C(Site,ℂ)) :
    (heatMass s:ℂ) * (∫ z, (siteHeat ℓ s z:ℂ) * f z) =
      ∫ x, (euclidHeat s x:ℂ) * f (shiftBy ℓ x) := by
  have hu := cont_int (μ:=volume) (siteHeat_cont hl hs)
  have he : (heatMass s:ℂ) • siteTest hu measurable_id =
      siteTest (euclidHeat_int hs) (shiftBy_cont ℓ).measurable := by
    have hd : Dense (Submodule.span ℂ (Set.range (mFourier (d:=Fin 3))) :
        Set C(Site,ℂ)) := by
      intro x
      change x ∈ (Submodule.span ℂ (Set.range (mFourier (d:=Fin 3)))).topologicalClosure
      rw [span_mFourier_closure_eq_top]
      exact Submodule.mem_top
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨p,rfl⟩
    change (heatMass s:ℂ) * (∫ z, (siteHeat ℓ s z:ℂ) * waveFn p z) =
      ∫ x, (euclidHeat s x:ℂ) * waveFn p (shiftBy ℓ x)
    rw [euclidHeat_fourier ℓ hs]
    have hp := siteHeat_coeff hl hs (-p)
    simp only [siteCoeff,neg_neg,heat,energy_neg] at hp
    simp_rw [mul_comm (siteHeat ℓ s _:ℂ)]
    rw [hp,heat]
  exact DFunLike.congr_fun he f

theorem siteHeat_push (hl : 0 < ℓ) (hs : 0 < s) {f : Site → ℝ} (hf : Continuous f) :
    heatMass s * (∫ z, siteHeat ℓ s z * f z) =
      ∫ x, euclidHeat s x * f (shiftBy ℓ x) := by
  have hu := siteHeat_pushC hl hs ⟨fun z ↦ ↑(f z),Complex.continuous_ofReal.comp hf⟩
  simp only [ContinuousMap.coe_mk,← Complex.ofReal_mul,integral_complex_ofReal,
    Complex.ofReal_inj] at hu
  exact hu

end CoulombBEC
