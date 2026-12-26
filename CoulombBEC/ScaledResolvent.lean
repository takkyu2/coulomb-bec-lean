module

public import CoulombBEC.FrequencyBudget

/-!
# Limit of the regular source at the scaled smoothing radius
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

variable (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (w : Lens b p R r)

variable (hp : p ≠ 0)
include h hl hd w hp

theorem finite_resolved (hz : Domain b.side z) (P : ℝ) :
    finiteResolved b (R/r) P p ψ z ^ 2 ≤ shiftForm b.side (form b.side ψ) z z * resolved b R r p ψ := by
  rw [finiteResolved,resolved,mul_pow]
  have ha := sq_sum_bound (kineticBracket b.side p ψ z) (finiteBracket b (R/r) P p ψ z)
  linear_combination 16*ha + 32*kineticBracket_bound h hz p +
    32*bracket h hl hd w hp hz P

theorem finite_sum (hs : Family b S) (P : ℝ) :
    Summable (fun i : S ↦ finiteResolved b (R/r) P p ψ i.val ^ 2 / gap b ψ i.val) ∧
      ∑' i : S, finiteResolved b (R/r) P p ψ i.val ^ 2 / gap b ψ i.val ≤ resolved b R r p ψ := by
  refine dual_spectral h hs (resolved_nn h w) _ ?_
    (fun _ hz ↦ finite_resolved h hl hd w hp hz P)
  intro s c
  simp only [finiteResolved,hs.kinetic_super h.eigen.regular,hs.finite_super h.eigen.regular,
    ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

theorem resolved_sum (hs : Family b S) :
    Summable (fun i : S ↦ tailResolved b (R/r) p ψ i.val ^ 2 / gap b ψ i.val) ∧
      ∑' i : S, tailResolved b (R/r) p ψ i.val ^ 2 / gap b ψ i.val ≤ resolved b R r p ψ := by
  refine spectral_closed (ι := S) (f := fun i ↦ tailResolved b (R/r) p ψ i.val ^ 2 / gap b ψ i.val)
    (F := fun P i ↦ finiteResolved b (R/r) P p ψ i.val ^ 2 / gap b ψ i.val)
    (fun i ↦ div_nonneg (sq_nonneg _) (h.gap_nonneg hs i))
    (fun i ↦ ((finiteResolved_limit h.eigen.regular (hs.eigen i).regular w.size p).pow 2).div_const (gap b ψ i.val))
    (Eventually.of_forall fun P s ↦ ?_)
  obtain ⟨hi,he⟩ := finite_sum h hl hd w hp hs P
  exact (hi.sum_le_tsum s (fun i _ ↦ div_nonneg (sq_nonneg _) (h.gap_nonneg hs i))).trans he

end Zoom

end CoulombBEC
