module

public import CoulombBEC.TallyModes

/-!
# Averaging the second moment over all common translations
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

theorem joint_int (hu : Continuous U) (hf : MemLp F 2 volume) :
    Integrable (fun p : Torus b.N × Site ↦
      ‖accumulated U (p.1+coShift b.N p.2)‖^2 * ‖F p.1‖^2) (volume.prod volume) := by
  let H (p : Torus b.N × Site) := ‖accumulated U (p.1+coShift b.N p.2)‖^2
  have hh : Continuous H := by
    have hs : Continuous (coShift b.N) := continuous_pi fun a ↦ continuous_apply a.2
    exact ((accumulated_cont hu).comp (continuous_fst.add (hs.comp continuous_snd))).norm.pow 2
  obtain ⟨C,hc⟩ := isCompact_univ.bddAbove_image hh.norm.continuousOn
  exact Integrable.bdd_mul (c:=C)
    (measurePreserving_fst.integrable_comp_of_integrable (normSq_int hf))
    hh.aestronglyMeasurable (ae_of_all _ fun p ↦ hc (Set.mem_image_of_mem _ (Set.mem_univ p)))

theorem invariant (h : Ground b ψ) (hf : RealWave F ψ) (hu : Continuous U) :
    (∫ X, ∫ z, ‖accumulated U (X+coShift b.N z)‖^2 * ‖F X‖^2) =
      expect F (fun X ↦ ‖accumulated U X‖^2) := by
  have he (z : Site) : (∫ X, ‖accumulated U (X+coShift b.N z)‖^2 * ‖F X‖^2) =
      expect F (fun X ↦ ‖accumulated U X‖^2) := by
    rw [expect,← integral_add_right_eq_self (fun X ↦ ‖accumulated U X‖^2 * ‖F X‖^2) (coShift b.N z)]
    apply integral_congr_ae
    filter_upwards [h.translate_all hf z] with X hx
    simp only [hx]
  rw [integral_integral_swap (f:=fun X z ↦ ‖accumulated U (X+coShift b.N z)‖^2 * ‖F X‖^2)
    (joint_int hu hf.lp)]
  simp only [he,integral_const,probReal_univ,one_smul]

end Fluct

end CoulombBEC
