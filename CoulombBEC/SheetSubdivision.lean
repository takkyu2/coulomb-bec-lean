module

public import CoulombBEC.SheetScales

/-!
# Choosing integer subdivisions on a continuum of box lengths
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

theorem grid_exists (g : Gate) (k : ℕ) (b : Box)
    (h : ((96+24*width k:ℕ):ℝ)*g.pitch ≤ b.side) :
    ∃ n : ℕ, 96 ≤ n ∧ 24*width k ≤ n ∧ g.Grid b n := by
  have hp := zero_lt_one.trans_le g.pitch_large
  let n := ⌊b.side/g.pitch⌋₊
  have hn : 96+24*width k ≤ n := Nat.le_floor ((le_div_iff₀ hp).mpr h)
  have np : 1 ≤ n := by omega
  have nh : (1:ℝ) ≤ n := by exact_mod_cast np
  have nn : (0:ℝ) < n := zero_lt_one.trans_le nh
  refine ⟨n,by omega,by omega,?_,?_⟩
  · rw [le_div_iff₀ nn,mul_comm]
    exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg b.side_pos.le hp.le))
  have he : b.side/g.pitch < (n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [div_le_iff₀ nn,show 2*g.pitch*n = (2*n)*g.pitch by ring,← div_le_iff₀ hp]
  linarith only [he,nh]

variable {ι : Type*} {l : Filter ι} {B : ι → Box} {τ δ η : ℝ}

def widthLimit (g : Gate) (k : ℕ) :=
  max (max 1 (2*g.pitch)) (max (reach g k)
    (max (6*g.tube+1) (((96+24*width k:ℕ):ℝ)*g.pitch)))

theorem widthLimit_one (g : Gate) (k : ℕ) : 1 ≤ widthLimit g k :=
  (le_max_left ..).trans (le_max_left ..)

theorem widthLimit_step (g : Gate) (k : ℕ) : 2*g.pitch ≤ widthLimit g k :=
  (le_max_right ..).trans (le_max_left ..)

theorem widthLimit_reach (g : Gate) (k : ℕ) : reach g k ≤ widthLimit g k :=
  (le_max_left ..).trans (le_max_right ..)

theorem sufficient (ht : Tuned g τ δ η k)
    (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    ∀ᶠ i in l, widthLimit g k ≤ (B i).side → ∃ n : ℕ, ∃ _hn : NeZero n, 96 ≤ n ∧ 24*width k ≤ n ∧
      Sufficient (B i) g τ η n k := by
  filter_upwards [hd.eventually (eventually_ge_atTop (16/g.count)),
    hd.eventually (eventually_ge_atTop (16/g.rate)),
    hd.eventually (eventually_ge_atTop g.density),
    hd.eventually (eventually_ge_atTop (g.minimumExpense τ)),
    hd.eventually (eventually_ge_atTop (16*g.growth τ/Sway.charge)),
    ((spoil_zero g k).comp hd).eventually_le_const (half_pos ht.pos)]
    with i h3 h4 h5 h6 h7 h8 hw'
  simp only [widthLimit,max_le_iff] at hw'
  have h1 := hw'.2.2.2
  have h2 := hw'.2.2.1
  obtain ⟨n,hn,hw,hg⟩ := grid_exists g k (B i) h1
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨n,inferInstance,hn,hw,⟨hg,by omega,ht.time,ht.short,ht.tube,ht.margin,ht.breadth,
    ?_,?_,?_,h5,Gate.funded h6⟩,h7,h8⟩
  · linarith only [h2]
  · rw [mul_comm]
    exact (div_le_iff₀ g.count_pos).mp h3
  rw [mul_comm]
  exact (div_le_iff₀ g.rate_pos).mp h4

end Fluct

end CoulombBEC
