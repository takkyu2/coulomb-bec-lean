module

public import CoulombBEC.HighRelative
public import CoulombBEC.BlockSeries

/-!
# A two-scale bound for the relative second moment on the whole reciprocal lattice
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

open Real

theorem power_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (ψ : Amp b.N) (S : Set (Amp b.N)) (p : Wave) (P : ℝ),
      1 ≤ b.side → 1 ≤ P → P^7 ≤ b.density → Ground b ψ → Complete b S → p ≠ 0 →
        spread b ψ p S / peak b.side p^2 ≤
          C * energy b.side p / (P^2 * max 1 (radius b.side p)^3) := by
  obtain ⟨C,hC,hx⟩ := block_cost (1/16)
  refine ⟨2*C,by positivity,fun b ψ S p P hl hP hd h hc hp ↦ ?_⟩
  let v := max 1 (radius b.side p)
  have hv : 1 ≤ v := le_max_left ..
  let x : Probe := ⟨b.density,P,v,energy b.side p,hP,hv,hd,energy_nonneg _ _,
    pow_le_pow_left₀ (radius_nonneg _ _) (le_max_right ..) _⟩
  have he := peak_pos b.side p
  have hn := b.num_pos
  have ht := energy_pos b.side_pos hp
  have hu := zero_lt_one.trans_le hP
  have hy := zero_lt_one.trans_le hv
  have hh := block_series he (h.gap_nonneg hc.1) (spread_sum h hc hp)
    (by positivity : 0 ≤ b.N * energy b.side p ^ 2 * (C/P^2*v^5) / peak b.side p ^ 2)
    (fun s κ hk hb ↦ block_width h hc hl hp hP hd rfl hk hb (hx x κ hk))
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (mul_pos hn ht)).mp
  refine hh.trans ?_
  have hq : v^4 ≤ peak b.side p ^ 2 := power_floor _ _
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hq) zero_le_two).trans ?_
  refine le_trans (b := (b.N * energy b.side p) *
    (2*C * energy b.side p / (P^2*v^3) * v^4)) (le_of_eq ?_) ?_
  · field_simp
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity)) (mul_pos hn ht).le

end Zoom

end CoulombBEC
