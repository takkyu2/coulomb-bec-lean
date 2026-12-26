module

public import CoulombBEC.CubicKernel

/-!
# Summing over the off-diagonal transfers with density-independent constants
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ P : ℝ} {t : Finset Wave} {c : Wave → ℝ} {p q : Wave}
    {b : Box} {ψ : Amp b.N}

def modeBudget (P : ℝ) := P^2 * (shellConstant * (P+1))

theorem modeBudget_pos (hP : 0 < P) : 0 < modeBudget P := by
  have := shellConstant_pos
  unfold modeBudget
  positivity

theorem underRadius.card (ht : underRadius ℓ P t) (hl : 0 < ℓ) (hP : 0 < P)
    (hz : 0 ∉ t) : (t.card : ℝ) ≤ ℓ^3 * modeBudget P := by
  have hu (p) (hp : p ∈ t) : (1:ℝ) ≤ P^2 * green ℓ p := by
    rw [green,mul_one_div,one_le_div (energy_pos hl (ne_of_mem_of_not_mem hp hz))]
    exact ht p hp
  have hs := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (ht.coulomb hl hP) (sq_nonneg _)).trans_eq
    (by unfold modeBudget;ring))

def cubicRate (P : ℝ) :=
  modeBudget P * (4*P^2 * potentialCut (2*P) + 2*P^2 * potentialCut P)

theorem Ground.cubic_row (h : Ground b ψ) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (hq : q ∈ t)
    (hz : 0 ∉ t) (hc : ∀ q ∈ t, c q ^ 2 ≤ green b.side q) :
    |(∑ p ∈ t, cubicEntry b.side c ψ q p) - (b.N:ℝ)^2 * (c q^2 * targetS b.side q)| ≤
      b.N * b.volume * (4*P^2 * potentialCut (2*P) + 2*P^2 * potentialCut P) := by
  have hw : underRadius b.side (2*P) (t.image fun p ↦ q-p) := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (ht.diff hp hq).trans_eq (by ring)
  have hh := h.coulomb_density hd hw (by positivity)
  rw [sum_image (fun _ _ _ _ e ↦ sub_right_inj.mp e)] at hh
  rw [← cubic_diag b.side c h.2.2.1 q,← sum_erase_eq_sub hq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun p hp ↦ cubic_offdiag b.side_pos ht hc ψ hq (mem_of_mem_erase hp)
      (ne_of_mem_of_not_mem (mem_of_mem_erase hp) hz) (mem_erase.mp hp).1)).trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg (erase_subset q t) (fun p _ _ ↦
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (green_nonneg _ _) (mass_nonneg _)))
      (mul_nonneg (by positivity) (mul_nonneg (green_nonneg _ _) (mass_nonneg _))))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*P^2))
    (mul_le_mul_of_nonneg_left (h.coulomb_density hd ht hP)
      (by positivity : 0 ≤ 2*P^2))).trans_eq (by ring)

theorem Ground.cubic_total (h : Ground b ψ) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q ^ 2 ≤ green b.side q) :
    |(∑ q ∈ t, ∑ p ∈ t, cubicEntry b.side c ψ q p) -
      (b.N:ℝ)^2 * (∑ q ∈ t, c q^2 * targetS b.side q)| ≤
    (b.N:ℝ)^2 * b.volume * (cubicRate P / b.density) := by
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun q hq ↦ h.cubic_row hd ht hP hq hz hc)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have := potentialCut_pos hP
  have := potentialCut_pos (mul_pos two_pos hP)
  have hn := b.num_pos
  have hv := b.vol_pos
  refine (mul_le_mul_of_nonneg_right (ht.card b.side_pos hP hz) (by positivity)).trans_eq ?_
  change b.volume * modeBudget P * _ = _
  unfold cubicRate Box.density
  field_simp

end CoulombBEC
