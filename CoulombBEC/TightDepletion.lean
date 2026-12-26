module

public import CoulombBEC.UpperInfrared

/-!
# Joint asymptotics as a consequence of tightness at the puncture
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {ι : Type*} {l : Filter ι} {A : ι → Box} {f : (i : ι) → State (A i).N}

theorem upper_cost_limit (hd : Tendsto (fun i ↦ (A i).density) l atTop) (u B : ℝ) :
    Tendsto (fun i ↦ upperCost u B (quarter (A i).density)) l (𝓝 0) := by
  have hp := quarter_limit.comp hd
  have ht := (tendsto_pow_atTop (n := 3) (by decide)).comp hp
  simpa only [upperCost, Function.comp_apply, zero_div, add_zero] using
    (((tendsto_const_nhds (x := variationConstant + 2 * shellConstant *
        (B + (staticConstant/4) / u^2))).div_atTop ht).add
      (((tendsto_const_nhds (x := staticRate)).div_atTop hp).div_const 4)).div_const (u^2)

theorem tight_depletion (h : ∀ i, ComplexGround (A i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (A i).side) (hd : Tendsto (fun i ↦ (A i).density) l atTop)
    (hI : ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, 0 < u ∧
      ∀ᶠ i in l, Low (energy (A i).side) (occupations (f i)) (u^2) ((A i).volume * ε)) :
    Tendsto (fun i ↦ (A i).density * (1 - complexQ (f i)) - boxSum (A i).side) l (𝓝 0) ∧
    Tendsto (fun i ↦ occupationDistance (A i) (f i)) l (𝓝 0) := by
  have hu : Tendsto (fun i ↦ max 0 ((A i).density * (1 - complexQ (f i)) -
      boxSum (A i).side)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨u,hu,ht⟩ := hI (ε/2) (half_pos hε)
    filter_upwards [hl, (quarter_limit.comp hd).eventually (eventually_ge_atTop 1), ht,
      (upper_cost_limit hd u (ε/2)).eventually (gt_mem_nhds (half_pos hε))]
      with i hi hp hn hc
    obtain ⟨ψ,hψ⟩ := ground_exists (A i)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_left _ _), (h i).q_eq hψ]
    have he : occupations (f i) = outside ψ := funext ((h i).count_eq hψ)
    rw [he] at hn
    change 1 ≤ quarter (A i).density at hp
    exact max_lt hε ((hψ.upper_from_low hi hp (quarter_pow (A i).density_pos).le hu hn).trans_lt
      (by linarith only [hc]))
  refine ⟨?_,occupation_of_depletion h hl hd hu⟩
  have ht := hu.sub (one_sided_depletion h hl hd)
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i ↦ ?_)
  dsimp only
  rw [max_def,max_def]
  split_ifs <;> linarith

end CoulombBEC
