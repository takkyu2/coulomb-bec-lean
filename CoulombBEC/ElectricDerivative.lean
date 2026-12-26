module

public import CoulombBEC.CubicTotal
public import CoulombBEC.StaticDeficit

/-!
# Form bound on the electric-field test and norm bound on the residual
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {t : Finset Wave} {c : Wave → ℝ} {P : ℝ}

def fieldDirichlet (P : ℝ) :=
  6*P^2 * (electricCost P + pairConstant P * (shellConstant * (P+1))) +
  fieldConstant * electricCost P

theorem fieldDirichlet_pos (hP : 0 < P) : 0 < fieldDirichlet P := by
  have := fieldConstant_pos
  have := electricCost_pos hP
  have := pairConstant_pos P
  have := shellConstant_pos
  unfold fieldDirichlet
  positivity

theorem Ground.electric_form (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (hc : ∀ q ∈ t, c q ^ 2 ≤ green b.side q) :
    (∑ i, (shiftForm b.side (form b.side ψ) (taggedField t c ψ i) (taggedField t c ψ i) +
      fieldConstant * mass (taggedField t c ψ i))) ≤
      (b.N:ℝ)^2 * b.volume * fieldDirichlet P := by
  have hw (a : Fin 3) (q) (hq : q ∈ t) :
      waveD b.side a c q ^ 2 ≤ P^2 * green b.side q := by
    have hx := pow_le_pow_left₀ (abs_nonneg _) (waveD_le ht hP c a hq) 2
    rw [sq_abs,mul_pow,sq_abs,mul_comm] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (hc q hq) (sq_nonneg _))
  have hh (a : Fin 3) := h.electric_scaled hl hd ht hP (pow_pos hP 2) (hw a)
  have hp (a : Fin 3) := (h.pair_power hl hd ht (waveD b.side a c)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum (hw a))
      (mul_nonneg (pairConstant_pos P).le (sq_nonneg _)))
  have hq (a : Fin 3) :
      pairPower t (waveD b.side a c) ψ ≤ pairConstant P * (b.N:ℝ)^2 *
      (P^2 * (b.volume * shellConstant * (P+1))) := by
    refine (hp a).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ht.coulomb b.side_pos hP) (sq_nonneg _))
      (mul_nonneg (pairConstant_pos P).le (sq_nonneg _))
  rw [sum_add_distrib,← mul_sum]
  refine (add_le_add ((h.field_grad t c).trans (sum_le_sum fun a _ ↦
    add_le_add (mul_le_mul_of_nonneg_left (hh a) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (hq a) (by norm_num : (0:ℝ) ≤ 2))))
    (mul_le_mul_of_nonneg_left (h.electric hl hd ht hP hc) fieldConstant_pos.le)).trans_eq ?_
  simp only [fieldDirichlet,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

def chargeError (b : Box) (ψ : Amp b.N) := (∑' q, |excess b ψ q|) / b.volume

def diffLoad (P d A : ℝ) := (1+P^2)^2 * (A + modeBudget P * (3*staticConstant/d))

theorem Ground.diff_load (h : Ground b ψ) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q ^ 2 ≤ green b.side q) :
    sampleLoad b.side t (diffModes b.side c ψ) ≤
      b.N * b.volume * diffLoad P b.density (chargeError b ψ) := by
  have hm (q) (hq : q ∈ t) :
      mass (diffModes b.side c ψ q) / profileW b.side q ≤
        (1+P^2)^2 * b.N * (|excess b ψ q| + 3 * staticConstant / b.density) := by
    have := energy_nonneg b.side q
    have hg := coefficient_energy _ _ (hc q hq)
    have hx := h.current_error hd (ne_of_mem_of_not_mem hq hz)
    have hd' := b.density_pos
    have hs := staticConstant_pos
    rw [profileW,weight,div_pow,one_pow,one_div,div_inv_eq_mul,mul_comm,mul_assoc _ (b.N:ℝ)]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (ht q hq)) 2)
      ?_ (mass_nonneg _) (sq_nonneg _)
    rw [diffModes,mass_scale]
    refine (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans ?_
    rw [show c q ^ 2 * ((b.N:ℝ)*energy b.side q * (|excess b ψ q|+3*staticConstant/b.density)) =
      (c q^2*energy b.side q) * ((b.N:ℝ)*(|excess b ψ q|+3*staticConstant/b.density)) by ring]
    exact mul_le_of_le_one_left (by positivity) hg
  refine (sum_le_sum hm).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have ht' := (excess_sum h).summable.abs.sum_le_tsum t (fun _ _ ↦ abs_nonneg _)
  have hr := mul_le_mul_of_nonneg_right (ht.card b.side_pos hP hz)
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) staticConstant_pos.le) b.density_pos.le)
  refine (mul_le_mul_of_nonneg_left (add_le_add ht' hr)
    (mul_nonneg (sq_nonneg _) b.num_pos.le)).trans_eq ?_
  unfold chargeError diffLoad
  change (1+P^2)^2 * (b.N:ℝ) * (_ + b.volume * _ * _) = _
  have := b.vol_pos
  field_simp

end CoulombBEC
