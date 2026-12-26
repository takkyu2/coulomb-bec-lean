module

public import CoulombBEC.Comparison

/-!
# Joint high-density limits, retaining the box condition on the infrared estimate
-/

@[expose] public section
noncomputable section
open Filter Topology Finset

namespace CoulombBEC

def quarter (d : ℝ) := d ^ (1 / 4 : ℝ)

theorem quarter_pow {d : ℝ} (hd : 0 < d) : quarter d ^ 4 = d := by
  rw [quarter, ← Real.rpow_mul_natCast hd.le, show (1 / 4 : ℝ) * (↑(4:ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

theorem quarter_cube {d : ℝ} (hd : 0 < d) : quarter d ^ 3 = d ^ (3 / 4 : ℝ) := by
  rw [quarter, ← Real.rpow_mul_natCast hd.le]
  norm_num

theorem occupation_nonnegative (b : Box) (ψ : State b.N) (p : Wave) :
    0 ≤ (1 + energy b.side p) * |occupations ψ p - reference b.side p| :=
  mul_nonneg (add_nonneg zero_le_one (energy_nonneg _ _)) (abs_nonneg _)

theorem finite_distance {b : Box} {ψ : State b.N} {P u : ℝ}
    (h : ComplexGround b ψ) (hs : SmallBox b P) (hu : 0 < u) :
    Summable (fun p ↦ (1 + energy b.side p) * |occupations ψ p - reference b.side p|) ∧
      occupationDistance b ψ ≤ numberError b.side P u + kineticError P := by
  have hh := finite_occupation_error h hs hu
  have hn := occupation_nonnegative b ψ
  exact ⟨summable_of_sum_le hn hh,
    (div_le_iff₀' b.vol_pos).mpr (Real.tsum_le_of_sum_le hn hh)⟩

variable {ι : Type*} {l : Filter ι} {B : ι → Box} {ψ : (i : ι) → State (B i).N}

theorem quarter_limit : Tendsto quarter atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)

theorem smallBox_eventually (hs : ∀ᶠ i in l, 1 ≤ (B i).side)
    (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hv : Tendsto (fun i ↦ (B i).side ^ 2 / (B i).density ^ (3/4 : ℝ)) l (𝓝 0)) :
    ∀ᶠ i in l, SmallBox (B i) (quarter (B i).density) := by
  have ha := quarter_limit.comp hd
  have hx := hv.const_mul (4 * shellConstant)
  rw [mul_zero] at hx
  filter_upwards [hs,ha.eventually (eventually_ge_atTop 1),hv.eventually (gt_mem_nhds zero_lt_one),
    hx.eventually (gt_mem_nhds zero_lt_one)] with i hi hp h1 h2
  refine ⟨hi,hp,(quarter_pow (B i).density_pos).le,?_⟩
  rw [quarter_cube (B i).density_pos]
  exact ⟨le_of_lt h1,le_of_lt h2⟩

theorem error_limit (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hv : Tendsto (fun i ↦ (B i).side ^ 2 / (B i).density ^ (3/4 : ℝ)) l (𝓝 0))
    (u : ℝ) :
    Tendsto (fun i ↦ numberError (B i).side (quarter (B i).density) u +
      kineticError (quarter (B i).density)) l (𝓝 (2 * shellConstant * u)) := by
  have hp := quarter_limit.comp hd
  have ht := (tendsto_pow_atTop (n := 3) (by decide)).comp hp
  have hk : Tendsto (fun i ↦ kineticError (quarter (B i).density)) l (𝓝 0) := by
    simpa only [kineticError, Function.comp_apply, zero_div, add_zero] using
      ((tendsto_const_nhds (x := balanceConstant)).div_atTop ht).add
        (((tendsto_const_nhds (x := staticRate)).div_atTop hp).div_const 4)
  have hm : Tendsto (fun i ↦ (B i).side ^ 2 *
      (balanceConstant / quarter (B i).density ^ 3)) l (𝓝 0) := by
    have ha := hv.const_mul balanceConstant
    rw [mul_zero] at ha
    refine ha.congr' (Eventually.of_forall fun i ↦ ?_)
    dsimp only
    rw [quarter_cube (B i).density_pos]
    ring
  have he := ((((tendsto_const_nhds (x := shellConstant * u)).add hm).add_const
    (shellConstant * u)).add (hk.div_const (u ^ 2))).add hk
  convert he using 2
  · rfl
  ring

theorem mesoscopic_errors (h : ∀ i, ComplexGround (B i) (ψ i))
    (hs : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hv : Tendsto (fun i ↦ (B i).side ^ 2 / (B i).density ^ (3/4 : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ (B i).density * (1 - complexQ (ψ i)) - boxSum (B i).side) l (𝓝 0) ∧
    Tendsto (fun i ↦ occupationDistance (B i) (ψ i)) l (𝓝 0) := by
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l,
      |(B i).density * (1 - complexQ (ψ i)) - boxSum (B i).side| < ε ∧
      |occupationDistance (B i) (ψ i)| < ε := by
    have ht : Tendsto (fun n ↦ 2 * shellConstant * dyadic n) atTop (𝓝 0) := by
      simpa using dyadic_limit.const_mul (2 * shellConstant)
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    filter_upwards [smallBox_eventually hs hd hv,
      (error_limit hd hv (dyadic n)).eventually (gt_mem_nhds hn)] with i hi h1
    have h2 := (finite_depletion (h i) hi (dyadic_pos n)).2
    have h3 := (finite_distance (h i) hi (dyadic_pos n)).2
    have h4 : 0 ≤ kineticError (quarter (B i).density) := by
      have hp := zero_lt_one.trans_le hi.2.1
      have := balanceConstant_pos
      have := staticRate_pos
      unfold kineticError
      positivity
    have h5 : 0 ≤ occupationDistance (B i) (ψ i) :=
      div_nonneg (tsum_nonneg (occupation_nonnegative _ _)) (B i).vol_pos.le
    rw [abs_of_nonneg h5]
    exact ⟨(h2.trans (le_add_of_nonneg_right h4)).trans_lt h1,h3.trans_lt h1⟩
  constructor <;> rw [Metric.tendsto_nhds] <;> intro ε hε
  · simpa only [Real.dist_eq, sub_zero] using (he ε hε).mono fun _ h ↦ h.1
  simpa only [Real.dist_eq, sub_zero] using (he ε hε).mono fun _ h ↦ h.2

theorem mesoscopic_coefficient (h : ∀ i, ComplexGround (B i) (ψ i))
    (hℓ : Tendsto (fun i ↦ (B i).side) l atTop) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hv : Tendsto (fun i ↦ (B i).side ^ 2 / (B i).density ^ (3/4 : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ (B i).density * (1 - complexQ (ψ i))) l (𝓝 depletionConstant) := by
  have ht := (mesoscopic_errors h (hℓ.eventually (eventually_ge_atTop 1)) hd hv).1
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using ht.add (boxSum_limit.comp hℓ)

end CoulombBEC
