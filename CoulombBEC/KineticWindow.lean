module

public import CoulombBEC.DriftBound
public import CoulombBEC.Remainder

/-!
# Removing the kinetic tail on the actual discrete lattice
-/

@[expose] public section
noncomputable section
open Finset Filter

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P R : ℝ}

def activeModes (b : Box) (P : ℝ) := (waveBall b P).erase 0

@[simp] theorem active_mem (b : Box) (P : ℝ) (q : Wave) :
    q ∈ activeModes b P ↔ q ≠ 0 ∧ energy b.side q ≤ P^2 := by simp [activeModes]

theorem active_radius (b : Box) (P : ℝ) :
    underRadius b.side P (activeModes b P) := fun q hq ↦ ((active_mem b P q).mp hq).2

theorem kinetic_cut (b : Box) (hP : 0 < P) :
    foldy b.side 1 - tangent b.side 1 ≤ targetK b (activeModes b P) +
      b.volume * (shellConstant/P^3) := by
  refine le_of_tendsto (kinetic_reference b.side_pos) (Eventually.of_forall fun s ↦ ?_)
  let t := s.filter fun p ↦ P^2 < energy b.side p
  have hb := coulomb_high b.side_pos hP t (fun p hp ↦ (mem_filter.mp hp).2.le)
  have hh : (∑ p ∈ t, energy b.side p * reference b.side p) ≤
      b.volume * (shellConstant/P^3) := by
    refine (sum_le_sum (s := t) (fun p hp ↦ tail_kinetic hP
      (show P^2 ≤ energy b.side p from (mem_filter.mp hp).2.le))).trans ?_
    rw [← sum_div]
    exact (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans_eq (by unfold Box.volume;ring)
  have hl : s.filter (fun p ↦ ¬P^2 < energy b.side p) ⊆ waveBall b P := fun p hp ↦
    (waveBall_mem b P p).mpr (le_of_not_gt (mem_filter.mp hp).2)
  rw [← sum_filter_add_sum_filter_not s (fun p ↦ P^2 < energy b.side p), add_comm]
  refine add_le_add ?_ hh
  refine (sum_le_sum_of_subset_of_nonneg hl
    (fun p _ _ ↦ mul_nonneg (energy_nonneg _ _) (reference_nonneg _ _))).trans_eq ?_
  rw [targetK,activeModes,sum_erase_eq_sub]
  · simp
  · simp [sq_nonneg]

theorem Ground.kinetic_window (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hP : 0 < P) (m : ℕ) :
    kinetic b.side ψ - targetK b (activeModes b P) ≤
      b.volume * (shellConstant/P^3 + foldyError b.density m + slopeCost/b.density) := by
  have hu := foldy_upper h hl m
  unfold form at hu
  linear_combination hu + tangent_lower h hd + kinetic_cut b hP

def screeningError (P R d A η : ℝ) :=
  shellConstant / P^3 + η + slopeCost/d +
    (P^2 * A + 3 * empiricalError P R d A)

theorem Ground.gradient_estimate (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hP : 0 < P) (hR : 0 < R) (m : ℕ) :
    gradientCost b (activeModes b P) (screening b.side) ψ / b.volume ≤
      screeningError P R b.density (chargeError b ψ) (foldyError b.density m) := by
  rw [div_le_iff₀ b.vol_pos,mul_comm,screeningError]
  have hz : 0 ∉ activeModes b P := by simp
  linear_combination h.gradient_compare hl hd (active_radius b P) hP hz hR +
    h.kinetic_window hl hd hP m

end CoulombBEC
