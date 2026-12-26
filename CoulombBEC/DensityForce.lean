module

public import CoulombBEC.LinearRate
public import CoulombBEC.FilteredStress

/-!
# An independent density-mode expression for the tapered Coulomb force
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ g : Amp b.N} {P : ℝ} {p : Wave} {S : Set (Amp b.N)}

theorem densityForce_limit (hf : Regular b.side ψ) (hg : Domain b.side g) (p : Wave) :
    Tendsto (fun P ↦ dot g (densityForce b P p ψ)) atTop (𝓝 (forceForm b p ψ g)) :=
  (force_limit hf hg p).congr' ((eventually_gt_atTop 0).mono fun _ hP ↦
    by simp only [densityForce_eq b hP])

theorem forceError_relative (b : Box) (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (p : Wave) :
    (peak b.side p)⁻¹^2 * forceError b.density P (energy b.side p) ≤ forceConstant / P^4 := by
  have hp := zero_lt_one.trans_le hP
  have hh := peak_pos b.side p
  refine (mul_le_mul_of_nonneg_left (forceError_rate b hP hd p) (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc,inv_pow,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),peak_sq,forceConstant]
  have hx : energy b.side p ≤ 1+energy b.side p ^ 2 := by
    nlinarith [sq_nonneg (energy b.side p - 1)]
  nlinarith only [mul_le_mul_of_nonneg_right hx (electricCost_pos (by norm_num : (0:ℝ) < 2)).le]

theorem force_approximation (h : Ground b ψ) (hl : 1 ≤ b.side) (hp : p ≠ 0)
    (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ P^2) :
    let f := densityForce b P p ψ - densityMode p ψ
    Domain b.side f ∧ Boson f ∧
    shiftForm b.side (form b.side ψ) f f ≤
      b.N * energy b.side p * (peak b.side p ^ 2 * (forceConstant / P^4)) := by
  have hr := zero_lt_one.trans_le hP
  have hd' := (one_le_pow₀ hP).trans hd
  have hh := h.force_regular hr hp hu
  rw [densityForce_eq b hr]
  refine ⟨hh.1,hh.2,(h.linear_force hl hd' hp hr hu).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg b.num_pos.le (energy_nonneg _ _)))⟩
  have hx := forceError_relative b hP hd p
  rw [inv_pow,inv_mul_eq_div,div_le_iff₀ (pow_pos (peak_pos _ _) _),mul_comm] at hx
  exact hx

theorem spread_residual (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ P^2) :
    Summable (fun i : S ↦ filteredWeight (peak b.side p) (gap b ψ i.val) *
      shortStress b P p ψ i.val ^ 2) ∧
    spread b ψ p S ≤ 2 * stressSum b P p ψ S / (b.N * energy b.side p) +
      2 * forceConstant / P^4 := by
  have hn := b.num_pos
  have ht := energy_pos b.side_pos hp
  obtain ⟨hs,hx⟩ := (h.filtered_bound hc hl ((one_le_pow₀ hP).trans hd) hp (zero_lt_one.trans_le hP) hu)
  refine ⟨hs,?_⟩
  apply (mul_le_mul_iff_right₀ (mul_pos hn ht)).mp
  rw [mul_add,mul_div_cancel₀ _ (mul_pos hn ht).ne']
  linear_combination hx + 2 * (b.N:ℝ) * energy b.side p * forceError_relative b hP hd p

end CoulombBEC
