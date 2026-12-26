module

public import CoulombBEC.Refinements

/-!
# Convergence of rounded endpoint laws, including measurable tests before rounding
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

variable {b : Box} {τ E ε : ℝ} {F : FieldFn b.N} {f : Amp b.N} {H : Torus b.N → ℝ}

theorem grid_near (hf : MemLp F 2 volume) (hF : normSq F = 1) :
    ∀ᶠ j in refinements b τ E F, j.Near F := by
  filter_upwards [grid_ready b τ E F] with j hj
  exact endpoint_near hf hF hj.1.1.rms_eq hj.1.2.1 hj.2

theorem configuration_scalar (hh : Continuous H) (he : 0 < ε) :
    ∀ᶠ m : ℕ+ in atTop, ∀ X, |H (meshConfig (meshLabels m.val X)) - H X| ≤ ε := by
  filter_upwards [configuration_close
    (show Continuous (fun p : Torus b.N × Torus b.N ↦ H p.1) from hh.comp continuous_fst) he]
    with m hm X
  exact hm X X

theorem rounded_error {m : ℕ+} (hf : MemLp F 2 volume) (hF : normSq F = 1)
    (hh : Continuous H) (ha : ∀ X, |H (meshConfig (meshLabels m.val X)) - H X| ≤ ε) :
    |expect F (fun X ↦ H (meshConfig (meshLabels m.val X))) - expect F H| ≤ ε := by
  have hi := rounded_int hf (gridWave H m)
  have hj := expect_int hf hh
  unfold expect
  erw [← integral_sub hi hj]
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono (hi.sub hj).abs ((normSq_int hf).const_mul ε) ?_).trans_eq ?_
  · intro X
    simp only [Pi.sub_apply,gridWave,← sub_mul,abs_mul, abs_of_nonneg (sq_nonneg ‖F X‖)]
    exact mul_le_mul_of_nonneg_right (ha _) (sq_nonneg _)
  · rw [integral_const_mul]
    change ε*normSq F = ε
    rw [hF,mul_one]

theorem grid_terminal (hf : MemLp F 2 volume) (hF : normSq F = 1) (hh : Continuous H) :
    Tendsto (fun j ↦ j.terminal H) (refinements b τ E F) (𝓝 (expect F H)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hh.norm.continuousOn
  have hb (X) : |H X| ≤ C := hC (Set.mem_image_of_mem _ (Set.mem_univ X))
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun j ↦ 3*j.err*C) (refinements b τ E F) (𝓝 0) := by
    simpa using ((grid_error b τ E F).const_mul 3).mul_const C
  filter_upwards [ht.eventually_lt_const (half_pos he),grid_near hf hF,
    (grid_space b τ E F).eventually (configuration_scalar (b:=b) hh (half_pos he))]
    with j hj hu ha
  rw [Real.dist_eq]
  have h₁ := hu (gridWave H j.m) C hc (fun x ↦ hb (meshConfig x))
  have h₂ := rounded_error (b:=b) hf hF hh ha
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le (h₁.trans_lt hj) h₂).trans_eq
    (add_halves ε))

theorem grid_marginal (hf : MemLp F 2 volume) (hF : normSq F = 1) (hh : Continuous H)
    (hτ : 0 < τ) (ht : τ ≤ 1) (he : 0 < ε) :
    ∀ᶠ j in refinements b τ E F, ∀ i : Fin (j.n+2),
      |j.average E (fun y ↦ H (meshConfig (y i))) - expect F H| ≤ ε := by
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hh.norm.continuousOn
  have hb (X) : |H X| ≤ C := hC (Set.mem_image_of_mem _ (Set.mem_univ X))
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have hl : Tendsto (fun j ↦ 120*j.err*C) (refinements b τ E F) (𝓝 0) := by
    simpa using ((grid_error b τ E F).const_mul 120).mul_const C
  filter_upwards [hl.eventually_le_const (half_pos he),grid_ready b τ E F,
    (Metric.tendsto_nhds.mp (grid_terminal (b:=b) (τ:=τ) (E:=E) hf hF hh)) _ (half_pos he)]
    with j ha hr hu i
  rw [Real.dist_eq] at hu
  have hi := GroundMesh.marginal hr.1.1 (j.step_pos hτ) hr.1.2.1.le hr.1.2.2.1
    ((j.inner_duration hτ).trans ht) i (H:=gridWave H j.m) hc (fun x ↦ hb (meshConfig x))
  exact (abs_sub_le _ (j.terminal H) _).trans
    ((add_le_add (hi.trans ha) hu.le).trans_eq (add_halves ε))

theorem grid_total (b : Box) (E : ℝ) (F : FieldFn b.N) (hτ : 0 < τ) (ht : τ ≤ 1) :
    Tendsto (fun j ↦ 𝔼 y, j.weight E y) (refinements b τ E F) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hl : Tendsto (fun j ↦ 120*j.err) (refinements b τ E F) (𝓝 0) := by
    simpa using (grid_error b τ E F).const_mul 120
  filter_upwards [hl.eventually_lt_const he,grid_ready b τ E F] with j ha hr
  rw [Real.dist_eq]
  exact (GroundMesh.mass_error hr.1.1 (j.step_pos hτ) hr.1.2.1.le hr.1.2.2.1
    ((j.inner_duration hτ).trans ht)).trans_lt ha

end CoulombBEC
