module

public import CoulombBEC.FieldGradient

/-!
# Control of the pair contribution to the field derivative by the density structure factor
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ P : ℝ} {f : Amp N} {b : Box} {ψ : Amp b.N} {t : Finset Wave}

theorem transfer_sub_wave (i j : Fin N) (p q : Wave) :
    transfer i j (q-p) = transfer i j q - transfer i j p := by
  simp only [transfer,sub_eq_add_neg,kick_add,kick_neg]
  abel

theorem pair_power_eq (hf : Domain ℓ f) (t : Finset Wave) (c : Wave → ℝ) :
    pairPower t c f = ∑ p ∈ t, ∑ q ∈ t, c p * c q * mass (densityMode (q-p) f) := by
  let M (z : Fin N × Fin N) (u : Wave × Wave) :=
    c u.1 * c u.2 * corr f f (transfer z.1 z.2 (u.2-u.1))
  have he := sum_comm (s := (univ : Finset (Fin N)) ×ˢ univ)
    (t := t ×ˢ t) (f := M)
  simp only [sum_product,M] at he
  conv_lhs =>
    simp only [pairPower,pairField,← dot_self,probe_dot hf,dot_move]
    simp only [← corr_dot,← transfer_sub_wave]
  refine he.trans ?_
  simp only [density_square hf,mul_sum]

theorem underRadius.diff (ht : underRadius ℓ P t) {p q : Wave} (hp : p ∈ t) (hq : q ∈ t) :
    energy ℓ (q-p) ≤ 4*P^2 := by
  linarith only [energy_para ℓ q p,energy_nonneg ℓ (q+p),ht q hq,ht p hp]

theorem Ground.density_profile (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (s : Finset Wave) :
    ∑ p ∈ s, profileW b.side p * mass (densityMode p ψ) ≤
      16 * fieldConstant * (b.N:ℝ)^2 := by
  refine (sum_congr rfl (fun p _ ↦ congrArg (fun u ↦ profileW b.side p * mass u)
    (density_move p ψ))).trans_le ?_
  refine (h.bottom.synth_partial hl hd (fun _ ↦ h.1) s).trans_eq ?_
  simp [h.stationary h.1,h.2.2.1]
  ring

theorem pairConstant_pos (P : ℝ) : 0 < pairConstant P := by
  have := fieldConstant_pos
  unfold pairConstant
  positivity

theorem Ground.row_density (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) {p : Wave} (hp : p ∈ t) :
    ∑ q ∈ t, mass (densityMode (q-p) ψ) ≤ pairConstant P * (b.N:ℝ)^2 := by
  have he := h.density_profile hl hd (t.image (fun q ↦ q-p))
  rw [sum_image (fun _ _ _ _ e ↦ sub_left_inj.mp e)] at he
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he (sq_nonneg (1+4*P^2))).trans_eq
    (by unfold pairConstant;ring))
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (mass_nonneg _) ?_
  rw [profileW,weight,← mul_pow,mul_one_div]
  exact one_le_pow₀ ((one_le_div (by have := energy_nonneg b.side (q-p);positivity)).mpr
    (add_le_add le_rfl (ht.diff hp hq)))

theorem Ground.pair_power (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (c : Wave → ℝ) :
    pairPower t c ψ ≤ pairConstant P * (b.N:ℝ)^2 * ∑ p ∈ t, (c p)^2 := by
  let M (p q : Wave) := c p ^ 2 * mass (densityMode (q-p) ψ)
  have hu (p q : Wave) : 2 * (c p * c q * mass (densityMode (q-p) ψ)) ≤ M p q + M q p := by
    have he : mass (densityMode (p-q) ψ) = mass (densityMode (q-p) ψ) := by
      have hx := structure_neg h.1 (q-p)
      rw [structureFactor,structureFactor,neg_sub] at hx
      exact (div_left_inj₀ b.num_pos.ne').mp hx
    unfold M
    rw [he,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (c p-c q)]) (mass_nonneg _)
  have hb := sum_le_sum (s := t) fun p _ ↦ sum_le_sum (s := t) fun q _ ↦ hu p q
  simp only [← mul_sum,sum_add_distrib] at hb
  rw [sum_comm (f := fun p q ↦ M q p),← pair_power_eq h.1] at hb
  refine le_trans (show pairPower t c ψ ≤ ∑ p ∈ t, ∑ q ∈ t, M p q by linarith only [hb]) ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  unfold M
  rw [← mul_sum,mul_comm (c p ^ 2)]
  exact mul_le_mul_of_nonneg_right (h.row_density hl hd ht hp) (sq_nonneg _)

end CoulombBEC
