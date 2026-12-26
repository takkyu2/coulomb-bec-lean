module

public import CoulombBEC.WindowPassage
public import CoulombBEC.UniformDissipation
public import CoulombBEC.PositiveGround
public import CoulombBEC.EventualUpper

/-!
# Uniform infrared windows for every high-density family of canonical boxes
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

variable {ι : Type*} {l : Filter ι} {B : ι → Box}
    {τ δ η : ℝ} {g : Gate} {k : ℕ}

theorem window_for_tuning (ht : Tuned g τ δ η k)
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    ∀ᶠ i in l, widthLimit g k ≤ (B i).side → WindowTest (B i) (widthLimit g k) (expense*η) := by
  choose f A hf _hp hF ha _ht using fun i ↦ oriented_ground (B i)
  have hx := (charge_error_tendsto hf hl hd).const_mul spectral
  rw [mul_zero] at hx
  have hw := Walk.uniform_dissipation hf hF hl hd (mul_pos zero_lt_two (reach_pos g k))
    ht.narrow.pos threshold δ
  filter_upwards [sufficient ht hd,hx.eventually_le_const ht.narrow.pos,hw] with i h1 h2 h3 h4
  obtain ⟨n,hn',hn,hk,hs⟩ := h1 h4
  obtain ⟨j,hj⟩ := common_grid (hf i) (hF i) (ha i) ht hs h2
    (h3 _ ht.time hs.calibrated.short _) hn hk
  refine hj.test hn ?_ (hf i) (hF i)
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  exact (div_le_iff₀ np).mp (hs.calibrated.grid.high.trans (widthLimit_step g k))

theorem uniform_window (hl : ∀ᶠ i in l, 1 ≤ (B i).side)
    (hd : Tendsto (fun i ↦ (B i).density) l atTop) (ε : ℝ) (he : 0 < ε) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ᶠ i in l, W ≤ (B i).side → WindowTest (B i) W ε := by
  obtain ⟨g,τ,δ,k,ht⟩ := tune (div_pos he expense_pos)
  refine ⟨_,widthLimit_one g k,?_⟩
  simpa only [mul_div_cancel₀ _ expense_pos.ne'] using window_for_tuning ht hl hd

end Fluct

end CoulombBEC
