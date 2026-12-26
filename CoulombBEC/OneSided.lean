module

public import CoulombBEC.Loss

/-!
# The joint liminf with no restriction on the rate of growth of the volume
-/

@[expose] public section
noncomputable section
open Filter Topology Finset

namespace CoulombBEC

variable {ι : Type*} {l : Filter ι} {B : ι → Box} {f : (i : ι) → State (B i).N}

theorem vanishing_kinetic_error (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    Tendsto (fun i ↦ kineticError (quarter (B i).density)) l (𝓝 0) := by
  have hp := quarter_limit.comp hd
  have ht := (tendsto_pow_atTop (n := 3) (by decide)).comp hp
  simpa only [kineticError, Function.comp_apply, zero_div, add_zero] using
    ((tendsto_const_nhds (x := balanceConstant)).div_atTop ht).add
      (((tendsto_const_nhds (x := staticRate)).div_atTop hp).div_const 4)

theorem vanishing_loss_error (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ i in l, lossError (quarter (B i).density) u < ε := by
  have ht : Tendsto (fun n ↦ shellConstant * dyadic n) atTop (𝓝 0) := by
    simpa using dyadic_limit.const_mul shellConstant
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hh : Tendsto (fun i ↦ lossError (quarter (B i).density) (dyadic n)) l
      (𝓝 (shellConstant * dyadic n)) := by
    simpa only [lossError,zero_div,add_zero] using
      (tendsto_const_nhds (x := shellConstant * dyadic n)).add
        ((vanishing_kinetic_error hd).div_const (dyadic n ^ 2))
  exact ⟨_,dyadic_pos n,hh.eventually (gt_mem_nhds hn)⟩

theorem one_sided_depletion (h : ∀ i, ComplexGround (B i) (f i))
    (hs : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    Tendsto (fun i ↦ max 0 (boxSum (B i).side - (B i).density * (1 - complexQ (f i))))
      l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u,hu,hsu⟩ := vanishing_loss_error hd hε
  filter_upwards [hs,(quarter_limit.comp hd).eventually (eventually_ge_atTop 1),hsu]
    with i hi hp hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_left _ _)]
  exact max_lt hε ((lower_all_boxes (h i) hi hp (quarter_pow (B i).density_pos).le hu).trans_lt hv)

theorem coefficient_lower (h : ∀ i, ComplexGround (B i) (f i))
    (hℓ : Tendsto (fun i ↦ (B i).side) l atTop) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, depletionConstant - ε < (B i).density * (1 - complexQ (f i)) := by
  have hh := (boxSum_limit.comp hℓ).sub
    (one_sided_depletion h (hℓ.eventually (eventually_ge_atTop 1)) hd)
  rw [sub_zero] at hh
  filter_upwards [hh.eventually (lt_mem_nhds (sub_lt_self depletionConstant hε))]
    with i hi
  exact hi.trans_le (sub_le_comm.mp (le_max_right _ _))

theorem occupation_of_depletion (h : ∀ i, ComplexGround (B i) (f i))
    (hs : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hu : Tendsto (fun i ↦ max 0 ((B i).density * (1 - complexQ (f i)) -
      boxSum (B i).side)) l (𝓝 0)) :
    Tendsto (fun i ↦ occupationDistance (B i) (f i)) l (𝓝 0) := by
  have hh : ∀ᶠ i in l, (B i).density * (1 - complexQ (f i)) ≤ numberConstant := by
    filter_upwards [hu.eventually (gt_mem_nhds shellConstant_pos)] with i hi
    have hv := (le_max_right _ _).trans hi.le
    have hw := (boxSum_bound (B i).side_pos).2
    unfold numberConstant shellConstant at *
    linarith only [hv,hw,staticConstant_pos,variationConstant_pos,depletionConstant_pos]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨u,hu',hsu⟩ := vanishing_loss_error hd he
  filter_upwards [hs,(quarter_limit.comp hd).eventually (eventually_ge_atTop 1),hh,hsu,
    hu.eventually (gt_mem_nhds he),(vanishing_kinetic_error hd).eventually (gt_mem_nhds he)]
    with i hi hp hn hv hw hk
  obtain ⟨ψ,hψ⟩ := ground_exists (B i)
  have hw' := (le_max_right _ _).trans_lt hw
  rw [(h i).q_eq hψ] at hn hw'
  have hg := hψ.distance_upper hi hp (quarter_pow (B i).density_pos).le hn hu'
  have hh' : 0 ≤ occupationDistance (B i) (f i) :=
    div_nonneg (tsum_nonneg (occupation_nonnegative _ _)) (B i).vol_pos.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hh',occupationDistance]
  simp only [(h i).count_eq hψ]
  apply hg.trans_lt
  change depleted (B i) ψ - boxSum (B i).side < ε/4 at hw'
  change lossError (quarter (B i).density) u < ε/4 at hv
  simp only [Function.comp_apply]
  linarith only [hw',hv,hk]

end CoulombBEC
