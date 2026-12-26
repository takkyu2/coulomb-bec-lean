module

public import CoulombBEC.ForceDerivative

/-!
# A volume-uniform error on one mode of the long-range part of the longitudinal force
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P r : ℝ} {t : Finset Wave} {p : Wave}

theorem Ground.electric_scaled (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (hr : 0 < r) {c : Wave → ℝ}
    (hc : ∀ p ∈ t, c p ^ 2 ≤ r * green b.side p) :
    fieldPower t c ψ ≤ r * ((b.N:ℝ)^2 * b.volume * electricCost P) := by
  let d (q : Wave) := c q / √r
  have he (q : Wave) : √r * d q = c q := mul_div_cancel₀ _ (by positivity)
  have hu (q) (hq : q ∈ t) : d q ^ 2 ≤ green b.side q := by
    rw [show d q = c q / √r from rfl,div_pow,Real.sq_sqrt hr.le,div_le_iff₀ hr,mul_comm]
    exact hc q hq
  have hh := mul_le_mul_of_nonneg_left (h.electric hl hd ht hP hu) (sq_nonneg (√r))
  rwa [← field_smul,show (fun p ↦ √r * d p) = c from funext he,Real.sq_sqrt hr.le] at hh

theorem Ground.smooth_rest_bound (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hp : p ≠ 0) (hP : 0 < P) (hu : energy b.side p ≤ P^2) :
    shiftForm b.side (form b.side ψ) (smoothRest b P p ψ) (smoothRest b P p ψ) ≤
    390 * energy b.side p ^ 2 * b.volume * electricCost (2*P) := by
  have hn := b.num_pos
  have hr := energy_pos b.side_pos hp
  have hh (a : Fin 3) := h.electric_scaled hl hd (forceModes_small hu) (by positivity)
    (by positivity : 0 < 130 * energy b.side p ^ 2) (c := forceSlope b.side P p a)
    (fun q hq ↦ forceSlope_bound hP hu a (mem_erase.mp hq).2)
  rw [h.rest_form,div_le_iff₀ (by positivity : 0 < (b.N:ℝ)^2)]
  refine (sum_le_sum (s := univ) fun a _ ↦ hh a).trans_eq ?_
  simp
  ring

end CoulombBEC
