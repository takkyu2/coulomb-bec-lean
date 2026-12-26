module

public import CoulombBEC.ScaledResolvent
public import CoulombBEC.ScaledDifference
public import CoulombBEC.BlockFrequency

/-!
# Spectral error for a block with a moving smoothing scale
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

variable (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (w : Lens b p R r)

def Block (b : Box) (ψ : Amp b.N) (p : Wave) {S : Set (Amp b.N)} (s : Finset S) (κ : ℝ) :=
  ∀ i ∈ s, Within (peak b.side p) κ (gap b ψ i.val)

def blockSum (b : Box) (ψ : Amp b.N) (p : Wave) {S : Set (Amp b.N)} (s : Finset S) :=
  ∑ i ∈ s, gap b ψ i.val * ((gap b ψ i.val - peak b.side p) * dot i.val (densityMode p ψ))^2

def loss (b : Box) (R r : ℝ) (p : Wave) (ψ : Amp b.N) (κ A B : ℝ) :=
  4 * ((A + (peak b.side p*(2*κ)^6)^4 * B) + (resolved b R r p ψ + mismatch b R r p))

variable {s : Finset S} {κ : ℝ}

include h hl hd w

theorem two_costs (hc : Complete b S) (hp : p ≠ 0) (hs : R/r < b.side/2)
    (hk : Block b ψ p s κ)
    {U V : S → ℝ} {A B : ℝ}
    (hu : inverseExpense b ψ S U A) (hv : inverseExpense b ψ S V B)
    (he : ∀ i : S, radialSource b (R/r) p ψ i.val = U i + gap b ψ i.val^2 * V i) :
    (peak b.side p*κ^6)^2 * blockSum b ψ p s ≤ loss b R r p ψ κ A B := by
  obtain ⟨hx,hx'⟩ := resolved_sum h hl hd w hp hc.1
  obtain ⟨hy,hy'⟩ := difference_sum h hl hd w hp hc
  have hg := h.gap_nonneg hc.1
  have hm (i : S) (hi : i ∈ s) := line_cost (hg i) (peak_pos _ _) (hk i hi)
    (by rw [← he]; exact h.radial_line hc.1 w.size hs p i :
      tailResolved b (R/r) p ψ i.val + (U i + gap b ψ i.val^2 * V i) =
      gap b ψ i.val * ((gap b ψ i.val^2 - peak b.side p^2) * dot i.val (densityMode p ψ) -
        tailDifference b (R/r) p ψ i.val))
  rw [blockSum,mul_sum]
  refine (sum_le_sum hm).trans ?_
  simp only [← mul_sum,sum_add_distrib,loss]
  have hu' := (hu.1.sum_le_tsum s (fun i _ ↦ div_nonneg (sq_nonneg _) (hg i))).trans hu.2
  have hv' := (hv.1.sum_le_tsum s (fun i _ ↦ div_nonneg (sq_nonneg _) (hg i))).trans hv.2
  have hi := (hx.sum_le_tsum s (fun i _ ↦ div_nonneg (sq_nonneg _) (hg i))).trans hx'
  have hj := (hy.sum_le_tsum s (fun i _ ↦ mul_nonneg (hg i) (sq_nonneg _))).trans hy'
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hu'
    (mul_le_mul_of_nonneg_left hv' (by positivity))) (add_le_add hi hj)) (by norm_num)

end Zoom

end CoulombBEC
