module

public import CoulombBEC.Bounds

/-!
# Spectral windows and an all-box result for the averaged f-sum
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {δ ε : ℝ} {p : Wave}

/-- Markov inequality on the actual longitudinal spectral measure. -/
theorem spectral_window (h : Ground b ψ) (hc : Complete b S) (p : Wave) (he : 0 < ε) :
    (fSum (energy b.side p) (response b ψ p S)).real
      {x | ε ≤ |x - peak b.side p|} ≤ spread b ψ p S / ε ^ 2 := by
  rw [le_div_iff₀' (sq_pos_of_pos he)]
  have hx : {x | ε ≤ |x - peak b.side p|} = {x | ε ^ 2 ≤ (x - peak b.side p) ^ 2} := by
    ext x
    simpa only [Set.mem_ofPred_eq, sq_abs] using
      (sq_le_sq₀ he.le (abs_nonneg (x - peak b.side p))).symm
  rw [hx]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    (spread_integral h hc p).1 _

theorem canonical_window (h : Ground b ψ) (hr : Parity ψ) (hc : Complete b S)
    (hℓ : 1 ≤ b.side) (hd : 1 ≤ b.density) (m : ℕ) (hl : 0 < δ) (hu : δ ≤ 1)
    (hp : p ≠ 0) (he : 0 < ε) :
    IsProbabilityMeasure (fSum (energy b.side p) (response b ψ p S)) ∧
    (fSum (energy b.side p) (response b ψ p S)).real {x | ε ≤ |x - peak b.side p|} ≤
      peak b.side p ^ 3 * (b.volume * averageCost b.density δ (foldyError b.density m)) / ε ^ 2 :=
  ⟨fSum_probability h hr hc hp, (spectral_window h hc p he).trans
    (div_le_div_of_nonneg_right (individual_spread h hc hℓ hd m hl hu p) (sq_nonneg _))⟩

theorem dyadic_limit : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem dyadic_double (n : ℕ) : dyadic (2*n) = dyadic n ^ 2 := by
  rw [dyadic, dyadic, mul_comm, pow_mul]

theorem dyadic_le_one (n : ℕ) : dyadic n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem static_and_spread_small (he : 0 < ε) :
    ∃ D : ℝ, ∀ b : Box, 1 ≤ b.side → D ≤ b.density →
      ∀ ψ : Amp b.N, Ground b ψ →
        (∑' p, |excess b ψ p|) / b.volume < ε ∧
        ∀ S, Complete b S → (∑' p, spread b ψ p S / peak b.side p ^ 3) / b.volume < ε := by
  have hn : Tendsto (fun n ↦ 32 * shellConstant * dyadic n) atTop (𝓝 0) := by
    simpa using dyadic_limit.const_mul (32 * shellConstant)
  obtain ⟨n,hn⟩ := (hn.eventually (gt_mem_nhds he)).exists
  let m := 2 * n
  let a := dyadic n
  have ha : 0 < a := dyadic_pos n
  have hf : Tendsto (fun d : ℝ ↦ foldyError d m) atTop (𝓝 (shellConstant * a ^ 2)) := by
    unfold foldyError m
    rw [dyadic_double]
    simpa using (tendsto_const_nhds (x := shellConstant * a ^ 2)).add
      ((tendsto_const_nhds (x := trialCost (2*n))).div_atTop tendsto_id)
  have hg : Tendsto (fun d : ℝ ↦ diffCost d a (foldyError d m))
      atTop (𝓝 (2 * shellConstant * a)) := by
    have hh := ((hf.add ((tendsto_const_nhds (x := slopeCost)).div_atTop tendsto_id)).add_const
      (a ^ 2 * shellConstant)).div_const a
    convert hh using 2
    · rfl
    field_simp
    ring
  have hs : Tendsto (fun d : ℝ ↦ staticCost d a (foldyError d m))
      atTop (𝓝 (8 * shellConstant * a)) := by
    convert (hg.const_mul 4).add
      ((tendsto_const_nhds (x := 2 * slopeCost)).div_atTop tendsto_id) using 2
    · rfl
    ring
  have hv : Tendsto (fun d : ℝ ↦ averageCost d a (foldyError d m))
      atTop (𝓝 (32 * shellConstant * a)) := by
    convert ((tendsto_const_nhds (x := 12 * staticConstant * shellConstant)).div_atTop
      tendsto_id).add (hg.const_mul 16) using 2
    · rfl
    ring
  change 32 * shellConstant * a < ε at hn
  have hk : 8 * shellConstant * a < ε := by linarith
  obtain ⟨D,hD⟩ := eventually_atTop.1
    (((eventually_ge_atTop (1:ℝ)).and (hs.eventually (gt_mem_nhds hk))).and
      (hv.eventually (gt_mem_nhds hn)))
  refine ⟨D, fun b hℓ hd ψ h ↦ ?_⟩
  obtain ⟨⟨hd',h1⟩,h2⟩ := hD b.density hd
  exact ⟨(uniform_static h hℓ hd' m ha (dyadic_le_one n)).trans_lt h1,
    fun _ hc ↦ (uniform_spread h hc hℓ hd' m ha (dyadic_le_one n)).2.trans_lt h2⟩

end CoulombBEC
