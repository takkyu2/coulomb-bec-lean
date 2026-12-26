module

public import CoulombBEC.DriftProbe

/-!
# Dominated convergence with the anchor estimate near the endpoints
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

def spread (k : ℕ) := 65*((k:ℝ)+1)/(width k:ℝ)^2
def down (k i : ℕ) := if i ≤ width k then min (spread k) (costRate i) else costRate i
def envelope (k : ℕ) := 2 * ∑' i, down k i

theorem spread_zero : Tendsto spread atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show (0:ℝ) ≤ 1/16 by norm_num) (by norm_num)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/16 by norm_num) (by norm_num)
  have ht := (h₁.add h₂).const_mul 65
  norm_num at ht
  apply ht.congr'
  filter_upwards with k
  simp only [spread,width,Nat.cast_pow,Nat.cast_ofNat]
  rw [← pow_mul,mul_comm k 2,pow_mul,div_pow,one_pow]
  norm_num
  ring

theorem width_large : Tendsto width atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 4)

theorem down_nn (k i : ℕ) : 0 ≤ down k i := by
  unfold down
  split
  · exact le_min (by unfold spread; positivity) (rate_pos _)
  exact rate_pos _

theorem down_le (k i : ℕ) : down k i ≤ costRate i := by
  unfold down
  split
  · exact min_le_right ..
  exact le_rfl

theorem down_series (k : ℕ) : Summable (down k) :=
  Summable.of_nonneg_of_le (down_nn k) (down_le k) rate_series

theorem envelope_nn (k : ℕ) : 0 ≤ envelope k :=
  mul_nonneg zero_le_two (tsum_nonneg (down_nn k))

theorem envelope_zero : Tendsto envelope atTop (𝓝 0) := by
  have hh (i : ℕ) : Tendsto (fun k ↦ down k i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds spread_zero
      (Eventually.of_forall fun k ↦ down_nn k i)
    filter_upwards [width_large.eventually (eventually_ge_atTop i)] with k hk
    rw [down,ite_eq_left hk]
    exact min_le_left ..
  have h := tendsto_tsum_of_dominated_convergence (f:=down) (g:=fun _ ↦ 0) rate_series hh
    (Eventually.of_forall fun k i ↦ by rw [Real.norm_of_nonneg (down_nn k i)]; exact down_le k i)
  unfold envelope
  simpa using h.const_mul 2

end Sway

end CoulombBEC
