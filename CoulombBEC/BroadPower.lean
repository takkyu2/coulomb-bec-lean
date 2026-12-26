module

public import CoulombBEC.BroadField

/-!
# Fifth-degree growth of the electric estimate in the transfer bandwidth
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {p q : Wave} {R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave}

def broadConstant := (pairConstant 1 + 64 * probeRate) * potentialCut 1

theorem broadConstant_pos : 0 < broadConstant :=
  mul_pos (add_pos (pairConstant_pos _) (mul_pos (by norm_num) probeRate_pos))
    (potentialCut_pos zero_lt_one)

theorem broad_pair (hP : 1 ≤ P) : pairConstant P ≤ pairConstant 1 * P^4 := by
  have hp : 1 ≤ P^2 := one_le_pow₀ hP
  have hh : (1+4*P^2)^2 ≤ ((1+4*(1:ℝ)^2)*P^2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hp]) 2
  have := fieldConstant_pos
  unfold pairConstant
  linear_combination 16 * fieldConstant * hh

theorem broad_cut (hP : 1 ≤ P) : potentialCut P ≤ potentialCut 1 * P := by
  unfold potentialCut
  linarith only [mul_le_mul_of_nonneg_left hP staticConstant_pos.le,
    mul_le_mul_of_nonneg_left hP shellConstant_pos.le]

theorem Ground.broad_electric (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hP : 1 ≤ P) (ht : underRadius b.side P t) (ha : 0 ≤ A)
    (hc : ∀ q ∈ t, u q^2 ≤ A * green b.side q) :
    fieldPower t u ψ ≤ A * ((b.N:ℝ)^2 * b.volume * broadConstant) * P^5 := by
  have hp := zero_lt_one.trans_le hP
  have hv := b.vol_pos
  have hn := b.num_pos
  have hm : (∑ q ∈ t, u q ^ 2) ≤ A * (b.volume * (potentialCut 1 * P)) := by
    refine (sum_le_sum hc).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ ha
    refine (ht.coulomb b.side_pos hp).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (broad_cut hP)) hv.le
    exact le_add_of_nonneg_right staticConstant_pos.le
  have hx : (∑ q ∈ t, mass (modeField u ψ q)) ≤ A * (b.N * (b.volume * (potentialCut 1 * P))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((h.coulomb_density hd ht hp).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (broad_cut hP) hv.le) hn.le)) ha)
    rw [mul_sum]
    refine sum_le_sum fun q hq ↦ ?_
    rw [modeField,mass_scale,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc q hq) (mass_nonneg _)
  have := probeRate_pos
  have hpc := pairConstant_pos 1
  refine (h.broad_field hl hd ht hP u).trans ((add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_right (broad_pair hP) (sq_nonneg _))
      hm (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hx (by positivity))).trans_eq ?_)
  unfold broadConstant
  ring

end CoulombBEC
