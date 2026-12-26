module

public import CoulombBEC.ReturningWave
public import CoulombBEC.RefinedEndpoints

/-!
# Bounded continuous tests of the squared landing wave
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

variable {τ E : ℝ} {H : Torus b.N → ℝ}

theorem test_limit (hf : MemLp F 2 volume) (hF : normSq F = 1) (hh : Continuous H)
    (hτ : 0 < τ) (ht : τ ≤ 1) :
    Tendsto (fun j : PathGrid b τ ↦ 𝔼 Y, j.arrival E Y ^ 2 * H (meshConfig Y))
      (refinements b τ E F) (𝓝 (expect F H)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hh.norm.continuousOn
  have hb (X) : |H X| ≤ C := hC (Set.mem_image_of_mem _ (Set.mem_univ X))
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have hg := grid_terminal (E:=E) (τ:=τ) hf hF hh
  have he := ((grid_error b τ E F).const_mul 120).mul_const C
  simp only [mul_zero,zero_mul] at he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [grid_ready b τ E F,he.eventually (gt_mem_nhds (half_pos hε)),
    (Metric.tendsto_nhds.mp hg) _ (half_pos hε)] with j hj hh' hk
  have ha := PathGrid.arrival_bound hj.1 hτ ht
  have hm := rms_error_test hj.1.1.2.1 hj.1.2.2.1 ha ha hc
    (fun Y ↦ hb (meshConfig Y))
  rw [PathGrid.terminal,Real.dist_eq] at hk
  simp only [sq] at hm hk ⊢
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_sub_le _ _ _)
    (lt_of_lt_of_eq (add_lt_add (hm.trans_lt hh') hk) (add_halves ε))

end Fluct

end CoulombBEC
