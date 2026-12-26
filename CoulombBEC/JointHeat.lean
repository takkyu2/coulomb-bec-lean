module

public import CoulombBEC.SiteHeatLower
public import CoulombBEC.HeatModes

/-!
# The free transition density of the labelled gas
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ s : ℝ}

theorem site_preserving (N : ℕ) :
    MeasurePreserving (fun X : Torus N ↦ site X) volume
      (Measure.pi fun _ ↦ (volume : Measure Site)) := by
  let f : Torus N →+ (Fin N → Site) := {
    toFun := fun X ↦ site X
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }
  have : SecondCountableTopology Site :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → UnitAddCircle))
  have : BorelSpace Site := inferInstance
  have : MeasurableAdd Site := ⟨fun _ ↦ (continuous_const.add continuous_id).measurable,
    fun _ ↦ (continuous_id.add continuous_const).measurable⟩
  have : Measure.IsAddHaarMeasure (volume : Measure Site) := inferInstance
  have : Measure.IsAddHaarMeasure (Measure.pi fun _ : Fin N ↦ (volume : Measure Site)) :=
    inferInstance
  change MeasurePreserving f volume _
  refine AddMonoidHom.measurePreserving (continuous_pi continuous_site) ?_ ?_
  · exact fun y ↦ ⟨fun a ↦ y a.1 a.2,rfl⟩
  · simp

theorem site_integral_prod (g : Fin N → Site → ℂ) (hg : ∀ i, Continuous (g i)) :
    (∫ X : Torus N, ∏ i, g i (site X i)) = ∏ i, ∫ z, g i z := by
  have h : Continuous (fun y : Fin N → Site ↦ ∏ i, g i (y i)) :=
    continuous_finsetProd _ fun i _ ↦ (hg i).comp (continuous_apply i)
  have hm := site_preserving N
  have hi := integral_map hm.measurable.aemeasurable
    (h.aestronglyMeasurable (μ:=Measure.map (fun X : Torus N ↦ site X) volume))
  rw [hm.map_eq,integral_fintype_prod_eq_prod] at hi
  exact hi.symm

def jointHeat (ℓ s : ℝ) (X : Torus N) := ∏ i, siteHeat ℓ s (site X i)

theorem jointHeat_cont (hl : 0 < ℓ) (hs : 0 < s) : Continuous (jointHeat (N:=N) ℓ s) :=
  continuous_finsetProd _ fun i _ ↦ (siteHeat_cont hl hs).comp (continuous_site i)

theorem jointHeat_pos (hl : 0 < ℓ) (hs : 0 < s) (X : Torus N) : 0 < jointHeat ℓ s X :=
  prod_pos fun _ _ ↦ siteHeat_pos hl hs _

theorem jointHeat_even (hl : 0 < ℓ) (hs : 0 < s) (X : Torus N) :
    jointHeat ℓ s (-X) = jointHeat ℓ s X := by
  exact prod_congr rfl fun i _ ↦ siteHeat_even hl hs (site X i)

theorem jointHeat_fc (hl : 0 < ℓ) (hs : 0 < s) (k : Config N) :
    fc (fun X ↦ (jointHeat ℓ s X:ℂ)) k = (dampCoeff ℓ s k:ℂ) := by
  have he (X : Torus N) : character (-k) X = ∏ i, waveFn (-(k i)) (site X i) := by
    rw [character_formula,Fintype.prod_prod_type]
    rfl
  simp only [fc,he,jointHeat,Complex.ofReal_prod,← prod_mul_distrib]
  rw [site_integral_prod (fun i z ↦ waveFn (-(k i)) z * (siteHeat ℓ s z:ℂ))
    (fun i ↦ (waveFn _).continuous.mul (Complex.continuous_ofReal.comp (siteHeat_cont hl hs)))]
  change (∏ i, siteCoeff (fun z ↦ (siteHeat ℓ s z:ℂ)) (k i)) = _
  simp_rw [siteHeat_coeff hl hs,← Complex.ofReal_prod,heat,← Real.exp_sum,← mul_sum]
  rfl

end CoulombBEC
