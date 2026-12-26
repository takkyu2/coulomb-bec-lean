module

public import CoulombBEC.DensityScale

/-!
# Single-mode concentration with a quantified intermediate-volume condition
-/

@[expose] public section
noncomputable section
open Filter Topology Real Finset MeasureTheory

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {ε : ℝ}

theorem spread_rate (h : Ground b ψ) (hc : Complete b S)
    (hℓ : 1 ≤ b.side) (hd : 1 ≤ b.density) :
    (∑' q, spread b ψ q S / peak b.side q ^ 3) / b.volume ≤
      responseConstant * √(logWeight b.density) := by
  obtain ⟨ha,hb⟩ := log_weight hd
  have hw := (one_div_pos.mpr b.density_pos).trans_le ha
  exact (uniform_spread h hc hℓ hd (logIndex b.density) (sqrt_pos_of_pos hw)
    (by nlinarith [Real.sq_sqrt hw.le])).2.trans (average_bound hd)

theorem window_rate (h : Ground b ψ) (hr : Parity ψ) (hc : Complete b S)
    (hℓ : 1 ≤ b.side) (hd : 1 ≤ b.density) (hp : p ≠ 0) (he : 0 < ε) :
    IsProbabilityMeasure (fSum (energy b.side p) (response b ψ p S)) ∧
    (fSum (energy b.side p) (response b ψ p S)).real {x | ε ≤ |x - peak b.side p|} ≤
      responseConstant * peak b.side p ^ 3 * b.volume * √(logWeight b.density) / ε ^ 2 := by
  obtain ⟨ha,hb⟩ := log_weight hd
  have hw := (one_div_pos.mpr b.density_pos).trans_le ha
  obtain ⟨hm,hh⟩ := canonical_window h hr hc hℓ hd (logIndex b.density) (sqrt_pos_of_pos hw)
    (by nlinarith [Real.sq_sqrt hw.le]) hp he
  refine ⟨hm,hh.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (average_bound hd)
    b.vol_pos.le) (pow_pos (peak_pos b.side p) 3).le).trans_eq (by ring)

theorem window_limit {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → Amp (B i).N} {T : (i : ι) → Set (Amp (B i).N)} {k : ι → Wave}
    (h : ∀ i, Ground (B i) (f i)) (hr : ∀ i, Parity (f i))
    (hc : ∀ i, Complete (B i) (T i)) (hk : ∀ i, k i ≠ 0)
    (hℓ : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hv : Tendsto (fun i ↦ (B i).volume ^ 2 * logWeight (B i).density) l (𝓝 0))
    {K : ℝ} (hK : ∀ᶠ i in l, energy (B i).side (k i) ≤ K) (he : 0 < ε) :
    Tendsto (fun i ↦ (fSum (energy (B i).side (k i)) (response (B i) (f i) (k i) (T i))).real
      {x | ε ≤ |x - peak (B i).side (k i)|}) l (𝓝 0) := by
  have ht : Tendsto (fun i ↦ responseConstant * (1+K)^3 *
      √((B i).volume ^ 2 * logWeight (B i).density) / ε ^ 2) l (𝓝 0) := by
    simpa using (hv.sqrt.const_mul (responseConstant * (1+K)^3)).div_const (ε ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ ht
  filter_upwards [hℓ, hd.eventually (eventually_ge_atTop 1), hK] with i h1 h2 h3
  have hm : peak (B i).side (k i) ≤ 1 + K := by
    have h4 := energy_nonneg (B i).side (k i)
    nlinarith [peak_sq (B i).side (k i)]
  refine (window_rate (h i) (hr i) (hc i) h1 h2 (hk i) he).2.trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (B i).vol_pos.le, ← mul_assoc]
  gcongr
  · exact (B i).vol_pos.le
  · exact responseConstant_pos.le
  · exact (peak_pos _ _).le

end CoulombBEC
