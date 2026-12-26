module

public import CoulombBEC.SheetDuration

/-!
# Area suppresses the local errors and the overlap cost simultaneously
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

open Sway

variable {k n m : ℕ} [NeZero n] {g : Gate} {R K : ℝ} {a : Sway.Square k → Cell n}

theorem area_large : Tendsto area atTop atTop := by
  have hh : Tendsto (fun k ↦ (width k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp width_large
  apply tendsto_atTop_mono _ hh
  intro k
  have hw : (1:ℝ) ≤ width k := by exact_mod_cast (dims k).1
  unfold area
  nlinarith

theorem passage_zero (g : Gate) (τ : ℝ) : Tendsto (passage g τ) atTop (𝓝 0) := by
  unfold passage
  simpa only [mul_zero] using
    (Frame.damped_zero.const_mul (PathGrid.Transit.cost g (ceiling g) τ)).const_mul 4

theorem tune {η : ℝ} (he : 0 < η) :
    ∃ (g : Gate) (τ δ : ℝ) (k : ℕ), Tuned g τ δ η k := by
  obtain ⟨g,hg,hm⟩ := gate_exists 50 (by norm_num : (0:ℝ)<1/4)
  obtain ⟨τ,hτ,ht,hu,hp⟩ := duration_exists g he
  obtain ⟨δ,hδ,hs,hc,hr,hb⟩ := tolerance_exists he
  obtain ⟨k,hk,hl⟩ := (((area_large.const_div_atTop densityCap).eventually_le_const hδ).and
    ((passage_zero g τ).eventually_le_const (half_pos he))).exists
  exact ⟨g,τ,δ,k,he,hτ,ht,hu,by linarith only [hm],hg.ge,hp,⟨hδ,hs,hk,hc,hr,hb⟩,hl⟩

theorem spoil_zero (g : Gate) (k : ℕ) : Tendsto (spoil g k) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (g.rate/4)
    (div_pos g.rate_pos (by norm_num))
  have hh := h.const_mul (16*(area k * threshold)^2*6)
  simp only [Real.rpow_one,mul_zero] at hh
  apply hh.congr'
  filter_upwards with d
  rw [spoil,PathGrid.refuse,show -(g.rate*d / 4) = -(g.rate / 4) * d by ring]
  ring

end Fluct

end CoulombBEC
