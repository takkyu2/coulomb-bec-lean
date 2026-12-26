module

public import CoulombBEC.Screening

/-!
# Comparison with the full equilibrium kinetic energy on any low-frequency set
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {t : Finset Wave} {P R : ℝ}

def targetK (b : Box) (t : Finset Wave) :=
  ∑ p ∈ t, energy b.side p * reference b.side p

theorem Ground.screened_power (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t) (hR : 0 < R) :
    (b.N:ℝ)⁻¹ ^ 2 *
      (∑ a, fieldPower t (waveD b.side a (screening b.side)) ψ) ≤
    targetK b t + 3 * b.volume * empiricalError P R b.density (chargeError b ψ) := by
  have hh (a : Fin 3) := h.sharp_field hl hd ht hP hz
    (c := waveD b.side a (screening b.side))
    (fun p hp ↦ drift_screened b.side_pos (ne_of_mem_of_not_mem hp hz) a) hR
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun a _ ↦ hh a))
    (sq_nonneg _)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_comm]
  simp only [← sum_mul,drift_square,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have he : (∑ q ∈ t, screening b.side q ^ 2 * energy b.side q * targetS b.side q) =
      targetK b t := sum_congr rfl fun q hq ↦
        drift_target b.side_pos (ne_of_mem_of_not_mem hq hz)
  rw [he]
  have hn := b.num_pos
  field_simp

theorem Ground.screened_signal (h : Ground b ψ)
    (ht : underRadius b.side P t) (hz : 0 ∉ t) :
    2 * targetK b t ≤
      (∑ p ∈ t, screening b.side p * energy b.side p * (1 - structureFactor p ψ)) +
      P^2 * b.volume * chargeError b ψ := by
  have hh := sum_le_sum (s := t) fun p hp ↦
    drift_deviation b ψ (ne_of_mem_of_not_mem hp hz) (ht p hp)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  rw [chargeError,mul_assoc,mul_div_cancel₀ _ b.vol_pos.ne']
  exact mul_le_mul_of_nonneg_left ((excess_sum h).summable.abs.sum_le_tsum t
    fun _ _ ↦ abs_nonneg _) (sq_nonneg _)

theorem Ground.gradient_compare (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t) (hR : 0 < R) :
    gradientCost b t (screening b.side) ψ ≤ kinetic b.side ψ - targetK b t +
      b.volume * (P^2 * chargeError b ψ +
        3 * empiricalError P R b.density (chargeError b ψ)) := by
  rw [h.gradient_cost_eq]
  linear_combination h.screened_power hl hd ht hP hz hR + h.screened_signal ht hz

end CoulombBEC
