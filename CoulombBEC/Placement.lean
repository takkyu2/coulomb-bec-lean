module

public import CoulombBEC.Replacement

/-!
# Point and cloud entries for a finite menu of labelled orbitals
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {i j : Fin N} {W : Torus N → ℝ} {F : FieldFn N}
variable {ι : Type} {L : ι → Site → ℂ} {U : Site → ℝ} {c : ℝ}

def readSite (L : ι → Site → ℂ) (x : Site) (v : Option ι) (φ : Site → ℝ) : ℝ :=
  match v with
  | none => φ x
  | some a => ∫ z, φ z * ‖L a z‖^2

def readPair (L : ι → Site → ℂ) (U : Site → ℝ) (x y : Site) (v w : Option ι) :=
  readSite L x v fun r ↦ readSite L y w fun s ↦ U (r-s)

theorem siteSub_law :
    MeasurePreserving (fun p : Site × Site ↦ p.1-p.2) (volume.prod volume) volume := by
  let f : Site × Site →+ Site := {
    toFun := fun p ↦ p.1-p.2
    map_zero' := sub_self _
    map_add' := by intro X Y; simp only [Prod.fst_add,Prod.snd_add]; abel }
  have : SecondCountableTopology Site := inferInstanceAs (SecondCountableTopology (Fin 3 → UnitAddCircle))
  have : BorelSpace Site := inferInstance
  have : MeasurableAdd Site := ⟨fun r ↦ (continuous_const.add continuous_id).measurable,
    fun r ↦ (continuous_id.add continuous_const).measurable⟩
  have : Measure.IsAddHaarMeasure (volume : Measure Site) := inferInstance
  have : Measure.IsAddHaarMeasure ((volume : Measure Site).prod (volume : Measure Site)) :=
    inferInstance
  change MeasurePreserving f (volume.prod volume) volume
  exact AddMonoidHom.measurePreserving (continuous_fst.sub continuous_snd)
    (fun z ↦ ⟨(z,0),sub_zero z⟩) (by simp)

theorem readPair_swap (hL : ∀ a, Continuous (L a)) (hu : Integrable U volume)
    (he : ∀ z, U (-z) = U z) (x y : Site) (v w : Option ι) :
    readPair L U x y v w = readPair L U y x w v := by
  have : SecondCountableTopology Site := inferInstanceAs (SecondCountableTopology (Fin 3 → UnitAddCircle))
  have : BorelSpace Site := inferInstance
  have hv (r s) : U (r-s) = U (s-r) := by rw [← he (r-s),neg_sub]
  cases v <;> cases w
  · exact hv x y
  · exact integral_congr_ae (ae_of_all _ fun z ↦ congrArg (· * _) (hv x z))
  · exact integral_congr_ae (ae_of_all _ fun z ↦ congrArg (· * _) (hv z y))
  rename_i a b
  let f (z : Site × Site) := U (z.1-z.2) * ‖L b z.2‖^2 * ‖L a z.1‖^2
  have hi : Integrable f (volume.prod volume) :=
    int_times_cont (int_times_cont (siteSub_law.integrable_comp_of_integrable hu)
      (((hL b).comp continuous_snd).norm.pow 2)) (((hL a).comp continuous_fst).norm.pow 2)
  simp only [readPair,readSite,← integral_mul_const]
  refine (integral_prod f hi).symm.trans ((integral_prod_symm f hi).trans ?_)
  exact integral_congr_ae (ae_of_all _ fun r ↦ integral_congr_ae
    (ae_of_all _ fun s ↦ by simp only [f,hv s r]; ring))

theorem readPair_fst (hL : ∀ a, Continuous (L a)) (hu : Integrable U volume)
    (y : Site) (w : Option ι) : Integrable (fun x ↦ readPair L U x y none w) volume := by
  have : SecondCountableTopology Site := inferInstanceAs (SecondCountableTopology (Fin 3 → UnitAddCircle))
  have : BorelSpace Site := inferInstance
  cases w with
  | none =>
    exact (measurePreserving_sub_right volume y).integrable_comp_of_integrable hu
  | some a =>
    exact (int_times_cont (siteSub_law.integrable_comp_of_integrable hu)
      (((hL a).comp continuous_snd).norm.pow 2)).integral_prod_left

end CoulombBEC
