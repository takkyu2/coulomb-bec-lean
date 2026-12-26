module

public import CoulombBEC.PathEntropy
public import CoulombBEC.CapExpectation
public import CoulombBEC.RefinedEndpoints
public import CoulombBEC.Bootstrap

/-!
# A volume-uniform mean logarithmic contrast in arbitrarily fine path grids
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E ε : ℝ} {F : FieldFn b.N} {f : Amp b.N}

theorem PathGrid.Valid.avg_le {j : PathGrid b τ} (hj : j.Valid E) (hτ : 0 < τ)
    {G H : j.Path → ℝ} (h : ∀ y, G y ≤ H y) :
    j.average E G ≤ j.average E H :=
  expect_le_expect fun y _ ↦ mul_le_mul_of_nonneg_left (h y) (hj.positive hτ y).le

theorem Ground.mean_contrast (h : Ground b f) (hF : RealWave F f)
    (hl : 1 < b.side/2) (hτ : 0 < τ) (ht : τ ≤ 1) (he : 0 < ε) :
    ∀ᶠ j in refinements b τ (form b.side f) F, j.pathCost (form b.side f) ≤
      τ * (kinetic b.side f + ε) := by
  let E := form b.side f
  have hn : normSq F = 1 := hF.mass_eq.trans h.2.2.1
  obtain ⟨r,hr,hu⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((h.capped_mean hF hl).eventually_const_le
      (show E - kinetic b.side f - ε/2 < form b.side f - kinetic b.side f from
        sub_lt_self _ (half_pos he)))).exists
  let H := fun X ↦ E - cappedEnergy b r X
  have hc : Continuous H := continuous_const.sub (cappedEnergy_cont b hr)
  have hp : expect F H ≤ kinetic b.side f + ε/2 := by
    unfold H
    rw [expect_sub hF.lp continuous_const (cappedEnergy_cont b hr),expect_const,hn]
    linarith only [hu]
  filter_upwards [grid_ready b τ E F,grid_marginal (b:=b) (E:=E) hF.lp hn hc hτ ht
    (half_pos he), (grid_cap b τ E F).eventually
      ((eventually_lt_nhds (show 0 < r from hr)).filter_mono nhdsWithin_le_nhds)]
      with j hj hm hc'
  have hi (i : Fin j.n) : j.average E
      (fun y ↦ E - cappedEnergy b j.cap (meshConfig (y i.castSucc.succ))) ≤
      kinetic b.side f + ε := by
    refine (hj.1.1.avg_le hτ (H:=fun y ↦ H (meshConfig (y i.castSucc.succ))) (fun y ↦
      sub_le_sub le_rfl (cappedEnergy_anti b hj.1.2.2.2 hc'.le _))).trans ?_
    linarith only [(abs_le.mp (hm i.castSucc.succ)).2,hp]
  rw [j.pathCost_eq hj.1.1 hτ]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ ↦ hi i)) (j.step_pos hτ).le).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_comm j.s]
  exact mul_le_mul_of_nonneg_right (j.inner_duration hτ) (add_nonneg (kinetic_nonneg ..) he.le)

end CoulombBEC
