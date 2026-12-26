module

public import CoulombBEC.Sites

/-!
# Haar laws for the displacement of one or two particles from a tagged particle
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {i j k : Fin N}

def relativeSite (i j : Fin N) (X : Torus N) := site X i - site X j

theorem relativeSite_preserving (h : i ≠ j) :
    MeasurePreserving (relativeSite i j) volume volume := by
  let f : Torus N →+ Site := {
    toFun := relativeSite i j
    map_zero' := sub_self _
    map_add' := by
      intro X Y
      simp only [relativeSite,site_add]
      abel }
  change MeasurePreserving f volume volume
  refine AddMonoidHom.measurePreserving ((continuous_site i).sub (continuous_site j)) ?_ ?_
  · intro r
    refine ⟨place i r,?_⟩
    change site (place i r) i - site (place i r) j = r
    simp [h.symm]
  · simp

theorem twoSites_preserving (h : i ≠ j) (h' : i ≠ k) (hh : j ≠ k) :
    MeasurePreserving (fun X ↦ (relativeSite i j X,relativeSite i k X)) volume
      (volume.prod volume) := by
  let f : Torus N →+ Site × Site := {
    toFun := fun X ↦ (relativeSite i j X,relativeSite i k X)
    map_zero' := Prod.ext (sub_self _) (sub_self _)
    map_add' := by
      intro X Y
      apply Prod.ext <;> simp only [relativeSite,site_add,Prod.fst_add,Prod.snd_add] <;> abel }
  have : SecondCountableTopology Site :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → UnitAddCircle))
  have : BorelSpace Site := inferInstance
  have : MeasurableAdd Site := ⟨fun r ↦ (continuous_const.add continuous_id).measurable,
    fun r ↦ (continuous_id.add continuous_const).measurable⟩
  have : Measure.IsAddHaarMeasure (volume : Measure Site) := inferInstance
  have : Measure.IsAddHaarMeasure ((volume : Measure Site).prod (volume : Measure Site)) :=
    inferInstance
  change MeasurePreserving f volume (volume.prod volume)
  refine AddMonoidHom.measurePreserving
    (((continuous_site i).sub (continuous_site j)).prodMk
      ((continuous_site i).sub (continuous_site k))) ?_ ?_
  · rintro ⟨r,s⟩
    refine ⟨place j (-r) + place k (-s),?_⟩
    apply Prod.ext <;> simp [f,relativeSite,h,h',hh,hh.symm]
  · simp

theorem relativeSite_omit {m : Fin N} (h : i ≠ m) (h' : j ≠ m) (X : Torus N) (z : Site) :
    relativeSite i j (X+place m z) = relativeSite i j X := by
  simp [relativeSite,h,h']

end CoulombBEC
