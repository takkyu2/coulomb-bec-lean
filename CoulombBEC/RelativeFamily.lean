module

public import CoulombBEC.ShortIncidence

/-!
# All relative displacements from a fixed label under Haar and the ground-state law
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {s : Finset (Fin N)} {i : Fin N}

def relativeFamily (i : Fin N) (s : Finset (Fin N)) (X : Torus N) : s → Site :=
  fun j ↦ relativeSite i j.val X

theorem relativeFamily_preserving (hi : i ∉ s) :
    MeasurePreserving (relativeFamily i s) volume (Measure.pi fun _ ↦ volume) := by
  let f : Torus N →+ (s → Site) := {
    toFun := relativeFamily i s
    map_zero' := funext fun _ ↦ sub_self _
    map_add' := by
      intro X Y
      funext j
      simp only [relativeFamily,relativeSite,site_add,Pi.add_apply]
      abel }
  have : SecondCountableTopology Site :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → UnitAddCircle))
  have : BorelSpace Site := inferInstance
  have : MeasurableAdd Site := ⟨fun r ↦ (continuous_const.add continuous_id).measurable,
    fun r ↦ (continuous_id.add continuous_const).measurable⟩
  have : Measure.IsAddHaarMeasure (volume : Measure Site) := inferInstance
  have : Measure.IsAddHaarMeasure (Measure.pi fun _ : s ↦ (volume : Measure Site)) :=
    inferInstance
  change MeasurePreserving f volume _
  refine AddMonoidHom.measurePreserving
    (continuous_pi fun j ↦ (continuous_site i).sub (continuous_site j.val)) ?_ ?_
  · intro z
    let X : Torus N := fun a ↦ if h : a.1 ∈ s then -(z ⟨a.1,h⟩ a.2) else 0
    refine ⟨X,?_⟩
    funext j
    change site X i - site X j.val = z j
    funext a
    simp [site,X,hi,j.property]
  · simp

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {t : Finset (Fin b.N)}
    {j : Fin b.N}

theorem Ground.relative_product (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hj : j ∉ t) (g : Fin b.N → Site → ℝ)
    (hI : ∀ i ∈ t, Integrable (g i) volume) (hg : ∀ i ∈ t, ∀ z, 0 ≤ g i z) :
    Integrable (fun X ↦ ∏ i ∈ t, g i (relativeSite j i X)) (positionLaw F) ∧
    (∫ X, ∏ i ∈ t, g i (relativeSite j i X) ∂positionLaw F) ≤
      marginalConstant (t.card+1) * ∏ i ∈ t, ∫ z, g i z := by
  have hc : DensityCap ψ (insert j t) (marginalConstant (insert j t).card) :=
    h.joint_marginal hl hd (insert j t)
  rw [card_insert_of_notMem hj] at hc
  have ho (i) (hi : i ∉ insert j t) (X z) :
      relativeFamily j t (X+place i z) = relativeFamily j t X := by
    simp only [mem_insert,not_or] at hi
    exact funext fun k ↦ relativeSite_omit (Ne.symm hi.1) (ne_of_mem_of_not_mem k.property hi.2) X z
  have hm := hc.test (marginalConstant_nn _) hF (relativeFamily_preserving hj) ho
    (Integrable.fintype_prod (f := fun i : t ↦ g i.val) (fun i ↦ hI i i.property))
    (fun z ↦ prod_nonneg fun i _ ↦ hg i i.property (z i))
  rw [integral_fintype_prod_eq_prod (fun i : t ↦ g i.val),
    prod_coe_sort t (fun i ↦ ∫ z, g i z)] at hm
  have he (X : Torus b.N) := prod_coe_sort t (fun i ↦ g i (relativeSite j i X))
  simpa only [Function.comp_def,relativeFamily,he] using hm

end CoulombBEC
