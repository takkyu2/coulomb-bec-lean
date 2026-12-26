module

public import CoulombBEC.BroadPower
public import CoulombBEC.ElectricTail

/-!
# Dilation of the sampling length at fixed particle number and original Hamiltonian
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {p q : Wave} {R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave}

def sampleRate (r : ℝ) := 32 * broadConstant * r^7

theorem sampleRate_pos (hr : 0 < r) : 0 < sampleRate r :=
  mul_pos (mul_pos (by norm_num) broadConstant_pos) (pow_pos hr _)

theorem underRadius.undilate (hr : 0 < r) (ht : underRadius (r*b.side) P t) :
    underRadius b.side (P*r) t := by
  intro q hq
  have hh := ht q hq
  rwa [energy_rescale _ hr,div_le_iff₀ (by positivity),← mul_pow] at hh

theorem Ground.dilated_power (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hr : 1 ≤ r) (hP : 1 ≤ P) (ht : underRadius (r*b.side) (2*P) t) (ha : 0 ≤ A)
    (hc : ∀ q ∈ t, u q^2 ≤ A * green (r*b.side) q) :
    fieldPower t u ψ ≤ A * ((b.N:ℝ)^2 * b.volume * sampleRate r) * P^5 := by
  have hr' := zero_lt_one.trans_le hr
  have hp : 1 ≤ 2*P := by linarith
  refine (h.broad_electric hl hd (one_le_mul_of_one_le_of_one_le hp hr)
    (ht.undilate hr') (mul_nonneg ha (sq_nonneg r)) ?_).trans_eq ?_
  · intro q hq
    simpa only [green_rescale _ hr',mul_assoc] using hc q hq
  unfold sampleRate
  ring

def dilatedScale (b : Box) (r A : ℝ) := 4 * A * ((b.N:ℝ)^2 * b.volume * sampleRate r)

theorem Ground.dilated_shell (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hr : 1 ≤ r) (hA : 0 < A) (hc : FieldDecay (r*b.side) A u t) (hP : 1 ≤ P)
    (ht : underRadius (r*b.side) (2*P) t) (hs : ∀ q ∈ t, P^2 < energy (r*b.side) q) :
    fieldPower t u ψ ≤ (1/(2*P))^2 * dilatedScale b r A := by
  have hp := zero_lt_one.trans_le hP
  have he (q) (hq : q ∈ t) : (u q)^2 ≤ A / P^10 * green (r*b.side) q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    apply le_trans _ (hc q hq).2
    have hh := pow_le_pow_left₀ (sq_nonneg P) (hs q hq).le 5
    rw [← pow_mul] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  refine (h.dilated_power hl hd hr hP ht (by positivity : 0 ≤ A/P^10) he).trans ?_
  have hv := b.vol_pos
  have hn := b.num_pos
  have hk := sampleRate_pos (zero_lt_one.trans_le hr)
  unfold dilatedScale
  field_simp
  nlinarith [one_le_pow₀ hP (n:=3)]

end CoulombBEC
