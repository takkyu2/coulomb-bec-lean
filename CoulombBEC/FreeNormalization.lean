module

public import CoulombBEC.ConditionalPath

/-!
# Finite grid normalization and global cost of a bounded centered restriction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E : ℝ} {F : FieldFn b.N} {f : Amp b.N}

theorem free_mass_limit (b : Box) (E : ℝ) (F : FieldFn b.N) (hτ : 0 < τ) :
    Tendsto PathGrid.fullFree (refinements b τ E F) (𝓝 1) := by
  apply tendsto_def.mpr
  intro S hS
  apply in_refinements.mpr
  refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun D ↦
    Eventually.of_forall fun ρ ↦ ?_
  have h := ((stepMass_limit b.side_pos
    (show 0 < clockStep τ D by unfold clockStep; positivity)).pow
    (clockInterior D + 1)).pow b.N
  rw [one_pow,one_pow] at h
  filter_upwards [h hS] with m hm u _ _
  rw [PathGrid.fullFree_eq]
  exact hm

theorem PathGrid.Valid.expense_bound {j : PathGrid b τ} (hj : j.Valid E) (hτ : 0 < τ)
    {ζ : j.Track → ℝ} (hz : ∀ x, |ζ x| ≤ 1) (h0 : (𝔼 x, j.single x * ζ x) = 0) :
    (𝔼 z, ∑ i, j.expense E ζ z i) / 8 ≤
      j.pathCost E + j.fullFree - 𝔼 y, j.weight E y := by
  have hm := expect_le_expect (s:=univ) fun z _ ↦ drift_entropy
    (hj.row_pos hτ z) (j.single_pos hτ) hz h0 (sq_pos_of_pos (hj.1.pos z))
  rw [expect_sub_distrib,expect_add_distrib,← expect_div,← expect_mul,← rms_sq,hj.rms_eq,
    one_pow,one_mul] at hm
  rw [j.cost_split,← j.total_end]
  exact hm

def entropyPrice := 8 * (staticConstant/4 + 3)

theorem entropyPrice_pos : 0 < entropyPrice := by
  unfold entropyPrice
  have := staticConstant_pos
  positivity

theorem Ground.global_expense (h : Ground b f) (hF : RealWave F f) (hl : 1 < b.side/2)
    (hd : 1 ≤ b.density) (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ (form b.side f) F, ∀ ζ : j.Track → ℝ, (∀ x, |ζ x| ≤ 1) →
      (𝔼 x, j.single x * ζ x) = 0 →
      (𝔼 z, ∑ i, j.expense (form b.side f) ζ z i) ≤ entropyPrice * τ * b.volume := by
  let E := form b.side f
  have hc := mul_pos hτ b.vol_pos
  filter_upwards [grid_ready b τ E F,h.mean_contrast hF hl hτ ht b.vol_pos,
    (grid_total b E F hτ ht).eventually_const_le (sub_lt_self 1 hc),
    (free_mass_limit b E F hτ).eventually_le_const (lt_add_of_pos_right 1 hc)]
      with j hj hm ha hb ζ hz h0
  unfold entropyPrice
  linarith only [hj.1.1.expense_bound hτ hz h0,hm,ha,hb,
    mul_le_mul_of_nonneg_left (uniform_kinetic h hd) hτ.le]

end CoulombBEC
