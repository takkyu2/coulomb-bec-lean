module

public import CoulombBEC.LinearBracket
public import CoulombBEC.HessianRate

/-!
# Inverse-frequency bound for the regularized part of the stress
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ z : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {P : ℝ}

def resolved (b : Box) (P : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  4 * (kineticBracket b.side p ψ z + regularBracket b P p ψ z)

def resolvedCost (b : Box) (P : ℝ) (p : Wave) (ψ : Amp b.N) :=
  32 * (energy b.side p * kineticBudget b ψ p +
    energy b.side p ^ 2 * b.volume * electricCost P / 4)

theorem fourth_nonnegative (b : Box) (ψ : Amp b.N) : 0 ≤ fourthKinetic b ψ :=
  tsum_nonneg fun _ ↦ mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

theorem cost_nn (h : Ground b ψ) (hP : 0 < P) (p : Wave) :
    0 ≤ resolvedCost b P p ψ := by
  have := energy_nonneg b.side p
  have := (hessian_bounds h).1
  have := fourth_nonnegative b ψ
  have := kinetic_nonneg b.side ψ
  have := b.vol_pos
  have := electricCost_pos hP
  unfold resolvedCost kineticBudget
  positivity

theorem resolved_bound (h : Ground b ψ) (hz : Domain b.side z) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hp : p ≠ 0) (hP : 0 < P) :
    resolved b P p ψ z ^ 2 ≤ shiftForm b.side (form b.side ψ) z z * resolvedCost b P p ψ := by
  rw [resolved,resolvedCost,mul_pow]
  have ha := sq_sum_bound (kineticBracket b.side p ψ z) (regularBracket b P p ψ z)
  linear_combination 16*ha + 32*kineticBracket_bound h hz p +
    32*regularBracket_bound h hz hl hd hp hP

theorem resolved_spectral (h : Ground b ψ) (hs : Family b S) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hp : p ≠ 0) (hP : 0 < P) :
    Summable (fun i : S ↦ resolved b P p ψ i.val ^ 2 / gap b ψ i.val) ∧
      ∑' i : S, resolved b P p ψ i.val ^ 2 / gap b ψ i.val ≤ resolvedCost b P p ψ := by
  refine dual_spectral h hs (cost_nn h hP p) _ ?_ (fun _ hz ↦ resolved_bound h hz hl hd hp hP)
  intro s c
  simp only [resolved,hs.kinetic_super h.eigen.regular,hs.regular_super h.eigen.regular,
    ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

end CoulombBEC
