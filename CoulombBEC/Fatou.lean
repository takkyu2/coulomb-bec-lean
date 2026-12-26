module

public import CoulombBEC.Optimized

/-!
# Removing a bounded multiplier cut for finitely many coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ENNReal

variable {N : ℕ} {U : FieldFn N}

theorem fatou_upper {f : ℕ → Torus N → ℝ} {g : Torus N → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (f n) volume) (hp : ∀ n X, 0 ≤ f n X)
    (hb : ∀ n, (∫ X, f n X) ≤ C) (hm : AEStronglyMeasurable g volume)
    (hg : ∀ X, 0 ≤ g X) (ht : ∀ X, Tendsto (fun n ↦ f n X) atTop (𝓝 (g X))) :
    Integrable g volume ∧ (∫ X, g X) ≤ C := by
  have hc : 0 ≤ C := le_trans (integral_nonneg (hp 0)) (hb 0)
  have hh : (∫⁻ X, ENNReal.ofReal (g X)) ≤ ENNReal.ofReal C := by
    have hl := lintegral_liminf_le' (u := atTop)
      (f := fun n X ↦ ENNReal.ofReal (f n X))
      (fun n ↦ (hi n).aemeasurable.ennreal_ofReal)
    refine le_trans (le_trans (lintegral_mono fun X ↦
      (ENNReal.tendsto_ofReal (ht X)).liminf_eq.ge) hl) ?_
    refine liminf_le_of_le ?_ ?_
    · isBoundedDefault
    intro b h
    obtain ⟨n,hn⟩ := h.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hp n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hn : 0 ≤ᵐ[volume] g := ae_of_all _ hg
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (lt_of_le_of_lt hh
    ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hc)

theorem clipped_l2 {ι : Type} [Fintype ι] {W : ι → FieldFn N} {F : FieldFn N} {C : ℝ}
    (hw : ∀ i, RealCoeffs (W i)) (hf : RealCoeffs F) (hh : MemLp F 2 volume)
    (hb : ∀ n, ∑ i, normSq (fun X ↦ clipField n (W i X) * F X) ≤ C) :
    (∀ i, MemLp (fun X ↦ W i X * F X) 2 volume) ∧
      ∑ i, normSq (fun X ↦ W i X * F X) ≤ C := by
  let f := fun n i X ↦ ‖clipField n (W i X)*F X‖^2
  let g := fun i X ↦ ‖W i X * F X‖^2
  have hi (n i) : Integrable (f n i) volume :=
    normSq_int (((hw i).clip n).bounded_mul (C := n)
      (fun _ ↦ clipField_bound _ _) hf hh).lp
  have hm (i) : AEStronglyMeasurable (g i) volume := ((hw i).mul hf).1.norm.pow 2
  have ht (X) : Tendsto (fun n ↦ ∑ i, f n i X) atTop (𝓝 (∑ i, g i X)) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖W i X‖)]
      with n hn
    simp [f,g,clipField,show ‖W i X‖ ≤ (n:ℝ) from hn]
  have hx := fatou_upper (f := fun n X ↦ ∑ i, f n i X)
    (fun n ↦ integrable_finsetSum _ fun i _ ↦ hi n i)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (C := C) (fun n ↦ by
      rw [integral_finsetSum _ (fun i _ ↦ hi n i)]
      exact hb n)
    (g := fun X ↦ ∑ i, g i X) (by
      exact Finset.aestronglyMeasurable_fun_sum _ (fun i _ ↦ hm i))
    (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) ht
  have hh' (i) : Integrable (g i) volume :=
    hx.1.mono_nonneg (hm i) (ae_of_all _ fun _ ↦ sq_nonneg _)
      (ae_of_all _ fun X ↦ single_le_sum (f := fun j ↦ g j X)
        (fun _ _ ↦ sq_nonneg _) (mem_univ i))
  refine ⟨fun i ↦ (memLp_two_iff_integrable_sq_norm ((hw i).mul hf).1).mpr (hh' i),?_⟩
  exact le_trans (integral_finsetSum _ (fun i _ ↦ hh' i)).symm.le hx.2

end CoulombBEC
