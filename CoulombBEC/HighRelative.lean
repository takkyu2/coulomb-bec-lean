module

public import CoulombBEC.BlockCost

/-!
# A frequency-dependent choice of radii for the exact canonical ground state
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

variable {C v τ : ℝ}

theorem mode (hl : 1 ≤ b.side) (ht : radius b.side p ≤ r) (hr : 1 ≤ r) :
    ShortMode b.side ((1/16)/r) p := by
  have hv := zero_lt_one.trans_le hr
  refine ⟨by positivity,?_,?_⟩
  · exact (div_le_self (by norm_num) hr).trans_lt (by linarith)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (1:ℝ)/16/r)).trans ?_
  rw [div_mul_cancel₀ _ hv.ne']
  norm_num

theorem power_floor (ℓ : ℝ) (p : Wave) :
    max 1 (radius ℓ p) ^ 4 ≤ peak ℓ p ^ 2 := by
  rw [peak_sq,energy]
  rcases le_total (radius ℓ p) 1 with h | h
  · rw [max_eq_left h,one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [max_eq_right h]
  exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) :
    (radius ℓ p ^2)^2 ≤ _).trans_eq' (by ring)

variable {s : Finset S} {κ : ℝ}

theorem block_width (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hP : 1 ≤ P) (hd : P^7 ≤ b.density) (he : max 1 (radius b.side p) = v)
    (hk : 1 ≤ κ) (hb : Block b ψ p s κ)
    (hT : totalTerm b.density (1/16) (P*(v*κ^2)) P (energy b.side p) κ ≤
      C / P^2 * v^5 * κ^10) :
    blockSum b ψ p s ≤ (b.N * energy b.side p^2 * (C/P^2*v^5) / peak b.side p^2) / κ^2 := by
  have hv := (le_max_left ..).trans_eq he
  have hs := (le_max_right ..).trans_eq he
  have hu : radius b.side p ≤ P*(v*κ^2) :=
    (hs.trans (le_mul_of_one_le_right (zero_le_one.trans hv) (one_le_pow₀ hk))).trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hv) (sq_nonneg _)) hP)
  have ht : 1 ≤ P*(v*κ^2) := one_le_mul_of_one_le_of_one_le hP (one_le_mul_of_one_le_of_one_le hv (one_le_pow₀ hk))
  have w : Lens b p (1/16) (P*(v*κ^2)) :=
    ⟨ht,by norm_num,pow_le_pow_left₀ (radius_nonneg _ _) hu _⟩
  have hh := moving_width h hl ((one_le_pow₀ hP).trans hd) w hc hp hP hd hb (mode hl hu ht)
  have := zero_lt_one.trans_le hk
  have := peak_pos b.side p
  refine (mul_le_mul_iff_right₀ (by positivity : 0 < (peak b.side p*κ^6)^2)).mp
    (hh.trans ((total_term h hl hP hd _ _ _ _).trans
      ((mul_le_mul_of_nonneg_left hT (mul_nonneg b.num_pos.le (sq_nonneg _))).trans_eq ?_)))
  field_simp

end Zoom

end CoulombBEC
