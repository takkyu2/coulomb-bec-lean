module

public import CoulombBEC.TailBracket

/-!
# Inverse-frequency bound for the smooth bracket, uniform in the truncation
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ z : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {R : ℝ}

def finiteResolved (b : Box) (R P : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  4 * (kineticBracket b.side p ψ z + finiteBracket b R P p ψ z)

def tailBudget (b : Box) (R : ℝ) (p : Wave) (ψ : Amp b.N) :=
  32 * (energy b.side p * kineticBudget b ψ p +
    4 * energy b.side p ^ 2 * smoothSize R * b.volume * electricCost 2)

theorem tailBudget_nn (h : Ground b ψ) (R : ℝ) (p : Wave) :
    0 ≤ tailBudget b R p ψ := by
  have := energy_nonneg b.side p
  have := (hessian_bounds h).1
  have := fourth_nonnegative b ψ
  have := kinetic_nonneg b.side ψ
  have := b.vol_pos
  have := electricCost_pos (by norm_num : (0:ℝ) < 2)
  have := smoothSize_pos R
  unfold tailBudget kineticBudget
  positivity

theorem finiteResolved_bound (h : Ground b ψ) (hz : Domain b.side z) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hp : p ≠ 0) (hr : 0 < R) (P : ℝ) :
    finiteResolved b R P p ψ z ^ 2 ≤ shiftForm b.side (form b.side ψ) z z * tailBudget b R p ψ := by
  rw [finiteResolved,tailBudget,mul_pow]
  have ha := sq_sum_bound (kineticBracket b.side p ψ z) (finiteBracket b R P p ψ z)
  linear_combination 16*ha + 32*kineticBracket_bound h hz p +
    32*finiteBracket_bound h hz hl hd hp hr P

theorem finiteResolved_spectral (h : Ground b ψ) (hs : Family b S) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hp : p ≠ 0) (hr : 0 < R) (P : ℝ) :
    Summable (fun i : S ↦ finiteResolved b R P p ψ i.val ^ 2 / gap b ψ i.val) ∧
      ∑' i : S, finiteResolved b R P p ψ i.val ^ 2 / gap b ψ i.val ≤ tailBudget b R p ψ := by
  refine dual_spectral h hs (tailBudget_nn h R p) _ ?_
    (fun _ hz ↦ finiteResolved_bound h hz hl hd hp hr P)
  intro s c
  simp only [finiteResolved,hs.kinetic_super h.eigen.regular,hs.finite_super h.eigen.regular,
    ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

end CoulombBEC
