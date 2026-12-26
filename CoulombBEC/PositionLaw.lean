module

public import CoulombBEC.TaggedObservable
public import CoulombBEC.Expected

/-!
# Domination of projected position distributions, including unbounded tests
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ENNReal

variable {N : ℕ} {I : Finset (Fin N)} {F : FieldFn N} {ψ : Amp N} {C : ℝ}

def positionLaw (F : FieldFn N) := volume.withDensity fun X ↦ ENNReal.ofReal (‖F X‖^2)

theorem positionLaw_apply (hF : RealWave F ψ) {A : Set (Torus N)} (ha : MeasurableSet A) :
    positionLaw F A = ENNReal.ofReal (∫ X in A, ‖F X‖^2) := by
  rw [positionLaw,withDensity_apply _ ha,
    ofReal_integral_eq_lintegral_ofReal (normSq_int hF.lp).integrableOn
      (ae_of_all _ (fun _ ↦ sq_nonneg _))]

theorem positionLaw_integral (hF : RealWave F ψ) (g : Torus N → ℝ) :
    (∫ X, g X ∂positionLaw F) = expect F g := by
  rw [positionLaw,integral_withDensity_eq_integral_toReal_smul₀
    ((normSq_int hF.lp).aemeasurable.ennreal_ofReal)
    (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,expect,mul_comm]

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
  {T : Torus N → Y}

theorem DensityCap.project (hc : DensityCap ψ I C) (hC : 0 ≤ C) (hF : RealWave F ψ)
    (ht : MeasurePreserving T volume ν)
    (ho : ∀ i ∉ I, ∀ X z, T (X + place i z) = T X) :
    (positionLaw F).map T ≤ ENNReal.ofReal C • ν := by
  refine Measure.le_iff.mpr fun A ha ↦ ?_
  have hm := ht.measurable ha
  rw [Measure.map_apply ht.measurable ha,positionLaw_apply hF hm,
    smul_apply,smul_eq_mul,← ht.measure_preimage ha.nullMeasurableSet]
  have he := hc.event hC hF hm (by
    intro i hi X z
    simp only [Set.mem_preimage,ho i hi])
  refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
  rw [ENNReal.ofReal_mul hC,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem DensityCap.test (hc : DensityCap ψ I C) (hC : 0 ≤ C) (hF : RealWave F ψ)
    (ht : MeasurePreserving T volume ν)
    (ho : ∀ i ∉ I, ∀ X z, T (X + place i z) = T X) {g : Y → ℝ}
    (hi : Integrable g ν) (hg : ∀ y, 0 ≤ g y) :
    Integrable (g ∘ T) (positionLaw F) ∧
    (∫ X, g (T X) ∂positionLaw F) ≤ C * ∫ y, g y ∂ν := by
  have hs := hi.smul_measure (ENNReal.ofReal_ne_top (r := C))
  have hl := hc.project hC hF ht ho
  have hu := hs.mono_measure hl
  refine ⟨(integrable_map_measure hu.aestronglyMeasurable ht.measurable.aemeasurable).mp hu,?_⟩
  rw [← integral_map ht.measurable.aemeasurable hu.aestronglyMeasurable]
  refine (integral_mono_measure hl (ae_of_all _ hg) hs).trans_eq ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul]

end CoulombBEC
