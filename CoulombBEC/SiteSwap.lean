module

public import CoulombBEC.PhysicalTrial

/-!
# Interchanging one particle and an independent Haar site
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {i j : Fin N} {W : Torus N → ℝ} {F : FieldFn N}

def swapSite (i : Fin N) (p : Torus N × Site) := (replace p.1 i p.2,site p.1 i)

theorem eq_of_sites {X Y : Torus N} (h : ∀ i, site X i = site Y i) : X = Y := by
  funext a
  exact congrFun (h a.1) a.2

theorem swapSite_invol (i : Fin N) : Function.Involutive (swapSite i) := by
  rintro ⟨X,z⟩
  refine Prod.ext (eq_of_sites fun j ↦ ?_) (site_replace X i z)
  by_cases hj : j = i <;> simp [swapSite,hj]

theorem swapSite_preserving (i : Fin N) :
    MeasurePreserving (swapSite i) (volume.prod volume) (volume.prod volume) := by
  let f : Torus N × Site →+ Torus N × Site := {
    toFun := swapSite i
    map_zero' := by
      refine Prod.ext (eq_of_sites fun j ↦ ?_) rfl
      by_cases hj : j = i <;> simp [swapSite,hj]; rfl
    map_add' := by
      intro X Y
      refine Prod.ext (eq_of_sites fun j ↦ ?_) (site_add _ _ _)
      by_cases hj : j = i <;> simp [swapSite,hj] }
  have : SecondCountableTopology Site := inferInstanceAs (SecondCountableTopology (Fin 3 → UnitAddCircle))
  have : SecondCountableTopology (Torus N) :=
    inferInstanceAs (SecondCountableTopology (Axis N → UnitAddCircle))
  have : BorelSpace Site := inferInstance
  have : BorelSpace (Torus N) := inferInstance
  have : MeasurableAdd Site := ⟨fun r ↦ (continuous_const.add continuous_id).measurable,
    fun r ↦ (continuous_id.add continuous_const).measurable⟩
  have : MeasurableAdd (Torus N) := ⟨fun r ↦ (continuous_const.add continuous_id).measurable,
    fun r ↦ (continuous_id.add continuous_const).measurable⟩
  have : Measure.IsAddHaarMeasure (volume : Measure Site) := inferInstance
  have : Measure.IsAddHaarMeasure (volume : Measure (Torus N)) := inferInstance
  have : Measure.IsAddHaarMeasure ((volume : Measure (Torus N)).prod (volume : Measure Site)) :=
    inferInstance
  change MeasurePreserving f (volume.prod volume) (volume.prod volume)
  exact AddMonoidHom.measurePreserving
    ((continuous_replace i).prodMk ((continuous_site i).comp continuous_fst))
    (swapSite_invol i).surjective (by simp)

def replaceAvg (i : Fin N) (W : Torus N → ℝ) (X : Torus N) :=
  ∫ z, W (replace X i z)

theorem replace_avg_int (i : Fin N) (hw : Integrable W volume) :
    Integrable (replaceAvg i W) volume :=
  ((measurePreserving_fst.comp (swapSite_preserving i)).integrable_comp_of_integrable hw).integral_prod_left

theorem replace_avg_swap (i : Fin N) (hw : Integrable W volume)
    {G : Torus N → ℝ} (hg : Continuous G) :
    (∫ z : Site, ∫ X, W X * G (replace X i z)) = ∫ X, replaceAvg i W X * G X := by
  let H (p : Torus N × Site) := W p.1 * G (replace p.1 i p.2)
  have hi : Integrable H (volume.prod volume) := by
    obtain ⟨C,hc⟩ := (HasCompactSupport.of_compactSpace G).exists_bound_of_continuous hg
    exact (measurePreserving_fst.integrable_comp_of_integrable hw).mul_bdd (c:=C)
      (hg.comp (continuous_replace i)).aestronglyMeasurable (ae_of_all _ fun _ ↦ hc _)
  have hh := swapSite_preserving i
  have he := hh.integral_comp (MeasurableEquiv.ofInvolutive _ (swapSite_invol i) hh.measurable).measurableEmbedding H
  change (∫ z, ∫ X, H (X,z)) = _
  rw [← integral_prod_symm H hi,← he,integral_prod (fun x ↦ H (swapSite i x)) (hh.integrable_comp_of_integrable hi)]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  dsimp only [replaceAvg]
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  exact congrArg (fun p ↦ W (replace X i z) * G p.1) ((swapSite_invol i) (X,z))

theorem int_times_cont {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] {μ : Measure Y} {W A : Y → ℝ}
    (hw : Integrable W μ) (ha : Continuous A) : Integrable (fun y ↦ W y * A y) μ := by
  obtain ⟨C,hc⟩ := (HasCompactSupport.of_compactSpace A).exists_bound_of_continuous ha
  exact hw.mul_bdd ha.aestronglyMeasurable (ae_of_all _ hc)

theorem replace_mixed_int (i : Fin N) (hw : Integrable W volume)
    {G : Torus N → ℝ} (hg : Continuous G) :
    Integrable (fun z : Site ↦ ∫ X, W X * G (replace X i z)) volume :=
  (int_times_cont (measurePreserving_fst.integrable_comp_of_integrable hw)
    (hg.comp (continuous_replace i))).integral_prod_right

end CoulombBEC
