module

public import CoulombBEC.Uncertainty
public import CoulombBEC.Bounds

/-!
# A sharp bound for the total variation of the mode energies
-/

@[expose] public section
noncomputable section
open Filter Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P : ℝ}

theorem balance_sum (h : Ground b ψ) :
    HasSum (balance b ψ) (form b.side ψ - foldy b.side 1) := by
  have hx := (h.1.outside_kinetic.sub (kinetic_reference b.side_pos)).add
    ((excess_sum h).div_const 4)
  convert hx using 1
  · ext p
    rw [balance, mul_sub]
  unfold form
  ring

theorem tail_kinetic (hP : 0 < P) {ℓ : ℝ} {p : Wave} (hp : P ^ 2 ≤ energy ℓ p) :
    energy ℓ p * reference ℓ p ≤ 1 / (energy ℓ p) ^ 2 / P ^ 2 := by
  have ht := (sq_pos_of_pos hP).trans_le hp
  have he := peak_pos ℓ p
  have hg := peak_large ℓ p
  have h1 : peak ℓ p - energy ℓ p ≤ 1 / energy ℓ p :=
    (plasma_diff_le _).trans (one_div_le_one_div_of_le ht hg.le)
  have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hg.le) h1 2
  rw [show reference ℓ p = (peak ℓ p - energy ℓ p) ^ 2 / (4 * energy ℓ p * peak ℓ p) from rfl]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity :
    0 ≤ 4 * energy ℓ p * peak ℓ p)) ht.le).trans ?_
  field_simp
  linarith

theorem balance_negative_sum (h : Ground b ψ) (hd : 1 ≤ b.density) (hP : 0 < P)
    (s : Finset Wave) :
    ∑ p ∈ s, max 0 (-balance b ψ p) ≤
      b.volume * ((1 - qZero ψ) * shellConstant * P + shellConstant / P ^ 3 +
        slopeCost / b.density) := by
  have hq := sub_nonneg.mpr (qZero_bounds b.num_pos h.1 h.2.2.1).2
  have hA := coulomb_low b.side_pos hP (s.filter fun p ↦ energy b.side p < P ^ 2)
    fun p hp ↦ (mem_filter.mp hp).2
  have hB := coulomb_high b.side_pos hP (s.filter fun p ↦ ¬energy b.side p < P ^ 2)
    fun p hp ↦ le_of_not_gt (mem_filter.mp hp).2
  have hC := negative_excess h hd
  have hm := (lattice_envelope b.side_pos).1.mul_left (3 * staticConstant / b.density)
  have hs := hm.of_nonneg_of_le (fun p ↦ le_max_left 0 _) (floor_excess h hd)
  have hv := (hs.sum_le_tsum s (fun _ _ ↦ le_max_left _ _)).trans hC
  refine le_trans ?_ ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA hq)
    (div_le_div_of_nonneg_right hB (sq_nonneg P))) hv).trans_eq ?_)
  · rw [sum_filter, sum_filter, mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p _ ↦ ?_
    by_cases hp : energy b.side p < P ^ 2
    · rw [ite_eq_left hp, ite_eq_right (not_not.mpr hp), zero_div, add_zero]
      exact le_add_of_le_of_nonneg (max_le (mul_nonneg hq (green_nonneg _ _)) (balance_floor h p))
        (le_max_left _ _)
    rw [ite_eq_right hp, ite_eq_left hp, mul_zero, zero_add]
    have h1 := tail_kinetic hP (le_of_not_gt hp)
    have h2 := mul_nonneg (energy_nonneg b.side p) (outside_nonneg ψ p)
    have hp' : 0 ≤ 1 / energy b.side p ^ 2 / P ^ 2 := by positivity
    refine max_le (add_nonneg hp' (le_max_left _ _)) ?_
    rw [balance]
    linarith only [h1,h2,le_max_left (0:ℝ) (-excess b ψ p),le_max_right (0:ℝ) (-excess b ψ p)]
  unfold Box.volume
  ring

def remainderCost (b : Box) (ψ : Amp b.N) (P : ℝ) (m : ℕ) :=
  foldyError b.density m + 2 * ((1 - qZero ψ) * shellConstant * P + shellConstant / P ^ 3 +
    slopeCost / b.density)

theorem balance_abs (h : Ground b ψ) (hℓ : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hP : 0 < P) (m : ℕ) :
    (∑' p, |balance b ψ p|) ≤ b.volume * remainderCost b ψ P m := by
  have hh := balance_sum h
  have hu := foldy_upper h hℓ m
  have hs (s : Finset Wave) :
      (∑ p ∈ s, |balance b ψ p|) ≤ (∑ p ∈ s, balance b ψ p) +
        2 * (b.volume * ((1 - qZero ψ) * shellConstant * P + shellConstant / P ^ 3 +
          slopeCost / b.density)) := by
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (balance_negative_sum h hd hP s) (by norm_num : (0:ℝ) ≤ 2)))
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ ↦ ?_
    exact abs_le.mpr ⟨by linarith [le_max_right (0:ℝ) (-balance b ψ p)],
      by linarith [le_max_left (0:ℝ) (-balance b ψ p)]⟩
  have hl := le_of_tendsto_of_tendsto hh.summable.abs.hasSum
    (Tendsto.add_const _ hh) (Eventually.of_forall hs)
  rw [remainderCost]
  linarith only [hl,hu]

end CoulombBEC
