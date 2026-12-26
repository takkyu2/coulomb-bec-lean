module

public import CoulombBEC.ShortResidual
public import CoulombBEC.ResolvedRate

/-!
# Explicit error outside a short physical ball
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {R P M : ℝ} {p : Wave}

def radialExpense (d R P M : ℝ) :=
  32 * (20*hessianConstant + staticConstant) / P^4 +
    (128 + 384 * (2*(1+M))^6) * smoothSize R * electricCost 2 / d + 2 * R^4 * coreError^2

theorem regularExpense_rate (h : Ground b ψ) (hl : 1 ≤ b.side) (R : ℝ)
    (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ M) (hm : M ≤ P^2) :
    regularExpense b R p ψ ≤
      b.N * energy b.side p * radialExpense b.density R P M := by
  have he := energy_nonneg b.side p
  have hv := b.vol_pos
  have hx := electricCost_pos (by norm_num : (0:ℝ) < 2)
  have hn := b.num_pos
  have ha := smoothSize_pos R
  have ht : energy b.side p ≤ peak b.side p ^ 2 := by
    rw [peak_sq]
    nlinarith [sq_nonneg (energy b.side p - 1)]
  have hh : (energy b.side p)^2 ≤ peak b.side p ^ 2 := by rw [peak_sq];linarith
  have hy : modeFactor b.side p ^ 6 ≤ peak b.side p ^ 2 * (2*(1+M))^6 := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (modeFactor_ge b.side p))
      (show modeFactor b.side p ≤ 2*(1+M) by unfold modeFactor;linarith) 6).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by rw [peak_sq];linarith [sq_nonneg (energy b.side p)])
  rw [regularExpense,tailBudget,tailError,slopeCostAt,inv_pow,inv_mul_eq_div,
    div_le_iff₀ (pow_pos (peak_pos _ _) _),radialExpense]
  have hr : (b.N:ℝ) * energy b.side p * ((128 + 384 * (2*(1+M))^6) *
      smoothSize R * electricCost 2 / b.density) =
      b.volume * energy b.side p * ((128 + 384 * (2*(1+M))^6) *
        smoothSize R * electricCost 2) := by
    have := b.density_pos
    rw [b.number]
    field_simp
  rw [mul_add ((b.N:ℝ)*energy b.side p),mul_add ((b.N:ℝ)*energy b.side p),hr]
  linear_combination 32*energy b.side p * budget_rate h hl hP hd (hu.trans hm) +
    128 * energy b.side p * smoothSize R * b.volume * electricCost 2 * ht +
    384 * energy b.side p * smoothSize R * b.volume * electricCost 2 * hy +
    2 * R^4 * coreError^2 * b.N * energy b.side p * hh

theorem radial_bound (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hr : 0 < R) (hs : R < b.side/2)
    (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ M) (hm : M ≤ P^2) :
    Summable (fun i : S ↦ radialTerm b R p ψ i.val) ∧
    spread b ψ p S ≤ 4 * (radialSum b R p ψ S / (b.N * energy b.side p) +
      radialExpense b.density R P M) := by
  have ht := mul_pos b.num_pos (energy_pos b.side_pos hp)
  obtain ⟨hi,hb,_⟩ := radial_spectral h hc hl ((one_le_pow₀ hP).trans hd) hp hr hs
  refine ⟨hi,(mul_le_mul_iff_right₀ ht).mp ?_⟩
  rw [mul_left_comm _ 4,mul_add ((b.N:ℝ)*energy b.side p),mul_div_cancel₀ _ ht.ne']
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (regularExpense_rate h hl R hP hd hu hm)) (by norm_num))

end CoulombBEC
