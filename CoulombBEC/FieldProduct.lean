module

public import CoulombBEC.GroundProduct

/-!
# Drift of smooth potential differences across any number of short steps
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {Q : Type} [Fintype Q] {b : Box} {E A L s ε : ℝ}
    {z : Q → Site} {v : Q → Space} {c : Q → ℝ}

theorem PointChain.left {n : ℕ} {F G : FieldFn b.N} (h : PointChain b E s n F G) :
    MemLp F 2 volume := by
  induction h with
  | zero _ hh => exact hh
  | more _ _ ih => exact ih

theorem driftTest_cont (hl : 1 < b.side/2) (z : Q → Site) (v : Q → Space) (c : Q → ℝ) :
    Continuous (driftTest b z v c) :=
  by
    change Continuous (fun X ↦ driftTest b z v c X)
    simp only [driftTest,linearProbe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact continuous_finsetSum _ fun q _ ↦ continuous_const.mul (fieldIncrement_cont hl _ _)

theorem weight_compare {F : FieldFn N} {U V : Torus N → ℝ}
    (hf : MemLp F 2 volume) (hu : Continuous U) (hv : Continuous V)
    (he : ∀ X, U X - V X ≤ A) :
    waveSize (weightedWave U F) ≤ Real.exp A * waveSize (weightedWave V F) := by
  apply waveSize_bound (Real.exp_pos A).le
  rw [normSq,normSq,← integral_const_mul]
  refine integral_mono (normSq_int (weight_lp hu hf)) ((normSq_int (weight_lp hv hf)).const_mul _)
    (fun X ↦ ?_)
  simp only [weight_norm]
  rw [← mul_pow,← mul_assoc,← Real.exp_add]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (he X))) (norm_nonneg _)) 2

theorem Bottom.drift_chain [Nonempty Q] (h : Bottom b E) (p : Pricing) (hl : 40 < b.side/2)
    (hd : 1 ≤ b.density) (hz : ApartSites b.side z) (ha : AreaCount b.side L z)
    (hv : ∀ q, ‖v q‖ ≤ 1/8) (hc : ∀ q, |c q| ≤ A) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ {n F G}, PointChain b E s n F G →
      waveSize (weightedWave (driftTest b z v c) G) ≤
      Real.exp (4*A*Fintype.card Q + n*s*(driftPrice p L A * Fintype.card Q / b.density + ε)) *
        waveSize (weightedWave (driftTest b z v c) F) := by
  obtain ⟨U,hu,hx,hk⟩ := h.field_twist p hl hd hz ha hv hc
  have hl' : 1 < b.side/2 := by linarith
  have hw := hu.cont b.side_pos
  have hj := driftTest_cont hl' z v c
  obtain ⟨δ,hδ,hh⟩ := hk.point_chain hu hl' he
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with t ht ht' n F G hg
  have ht₀ : 0 ≤ t := le_of_lt ht
  have hm := waveSize_bound (Real.exp_pos _).le (hh t ⟨ht₀,ht'.le⟩ hg)
  have hy := weight_compare (hg.right hl' ht₀) hj hw (fun X ↦
    (le_abs_self _).trans ((abs_sub_comm ..).le.trans (hx X)))
  have hi := weight_compare hg.left hw hj (fun X ↦ (le_abs_self _).trans (hx X))
  refine hy.trans ((mul_le_mul_of_nonneg_left (hm.trans
    (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

end CoulombBEC
