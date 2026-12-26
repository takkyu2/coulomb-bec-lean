module

public import CoulombBEC.ShiftedEnvelope

/-!
# Sampled smooth force and bracket fields
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ℓ R L : ℝ} {p q : Wave} {A x : ℝ}

theorem decay_implies (hl : 0 < ℓ) (hq : q ≠ 0)
    (hx : (1+energy ℓ q)^5 * energy ℓ q * x^2 ≤ A) :
    x^2 ≤ A * green ℓ q ∧ energy ℓ q^5 * x^2 ≤ A * green ℓ q := by
  have he := energy_pos hl hq
  rw [green,← mul_div_assoc,mul_one,le_div_iff₀ he,le_div_iff₀ he]
  have hm := one_le_pow₀ (show 1 ≤ 1+energy ℓ q by linarith) (n := 5)
  have hp := pow_le_pow_left₀ he.le (le_add_of_nonneg_left zero_le_one) 5
  exact ⟨by linear_combination hx + energy ℓ q * x^2 * hm,
    by linear_combination hx + energy ℓ q * x^2 * hp⟩

theorem proj_decay (hl : 0 < ℓ) (hr : 0 < R) (L : ℝ) (p : Wave) (t : Finset Wave) :
    FieldDecay ℓ (energy ℓ p * smoothSize R) (finiteProj ℓ R L p) t := by
  intro q _
  by_cases hq : q = 0
  · simp [hq]
  apply decay_implies hl hq
  have he := energy_nonneg ℓ q
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+energy ℓ q) (by decide : 5 ≤ (6:ℕ))) he)
      (sq_nonneg _)) (finiteProj_decay hl hr L p q)

theorem slope_decay (hl : 0 < ℓ) (hr : 0 < R) (L : ℝ) (p : Wave) (a : Fin 3)
    (t : Finset Wave) (ht : 0 ∉ t) :
    FieldDecay ℓ (slopeCostAt ℓ R p) (finiteSlope ℓ R L p a) t := by
  intro q hq
  apply decay_implies hl (show q ≠ 0 from fun h ↦ ht (h ▸ hq))
  have hv : (((q-p) a:ℝ) * mesh ℓ)^2 ≤ energy ℓ (p-q) := by
    rw [← energy_neg,neg_sub,energy_components]
    exact single_le_sum (f := fun k ↦ (((q-p) k:ℝ) * mesh ℓ)^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ a)
  rw [finiteSlope,mul_pow]
  have := energy_nonneg ℓ q
  linear_combination finitePair_decay hl hr L p q +
    (1+energy ℓ q)^5 * energy ℓ q * finitePair ℓ R L p q ^ 2 * hv

theorem slopeCostAt_pos (hl : 0 < ℓ) (R : ℝ) (hp : p ≠ 0) : 0 < slopeCostAt ℓ R p := by
  have hx := smoothSize_pos R
  have he := energy_pos hl hp
  have hm := zero_lt_one.trans_le (modeFactor_ge ℓ p)
  unfold slopeCostAt
  positivity

end CoulombBEC
