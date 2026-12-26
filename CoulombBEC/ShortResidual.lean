module

public import CoulombBEC.ShortSource

/-!
# A two-sided comparison between the full spread and the short-range spectral cost
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {R : ℝ}

theorem radial_algebra {w e x r c d : ℝ} (hw : 0 ≤ w) (he : 0 < e)
    (h : r + c = w * ((w^2 - e^2) * x - d)) :
    c^2/w/(w+e)^2 ≤ 4 * (w * ((w-e)*x)^2 + e⁻¹^2 * (r^2/w + w*d^2)) ∧
    w * ((w-e)*x)^2 ≤ 4 * (c^2/w/(w+e)^2 + e⁻¹^2 * (r^2/w + w*d^2)) := by
  have ha := filtered_pair he hw (sub_add_cancel ((w^2-e^2)*x) d)
  have hb := inverse_line hw he h
  constructor
  · linarith only [ha.1,hb.1,show 0 ≤ e⁻¹^2 * (r^2/w) by positivity]
  · linarith only [ha.2,hb.2,show 0 ≤ e⁻¹^2 * (w*d^2) by positivity]

def regularExpense (b : Box) (R : ℝ) (p : Wave) (ψ : Amp b.N) :=
  (peak b.side p)⁻¹^2 * (tailBudget b R p ψ + tailError b R p)

theorem radial_spectral (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hp : p ≠ 0) (hr : 0 < R) (hs : R < b.side/2) :
    Summable (fun i : S ↦ radialTerm b R p ψ i.val) ∧
    (b.N:ℝ) * energy b.side p * spread b ψ p S ≤
      4 * (radialSum b R p ψ S + regularExpense b R p ψ) ∧
    radialSum b R p ψ S ≤ 4 * ((b.N:ℝ) * energy b.side p * spread b ψ p S +
      regularExpense b R p ψ) := by
  obtain ⟨ha,ha'⟩ := tailResolved_spectral h hc.1 hl hd hp hr
  obtain ⟨hb,hb'⟩ := tailDifference_spectral h hc hl hd hp hr
  let e := peak b.side p
  have ht := spread_sum h hc hp
  have hu := (ha.hasSum.add hb.hasSum).mul_left (e⁻¹^2)
  have hx (i : S) := radial_algebra (h.gap_nonneg hc.1 i) (peak_pos b.side p)
    (h.radial_line hc.1 hr hs p i)
  have hz := ((ht.add hu).mul_left 4)
  have hn (i : S) : 0 ≤ radialTerm b R p ψ i.val :=
    div_nonneg (div_nonneg (sq_nonneg _) (h.gap_nonneg hc.1 i)) (sq_nonneg _)
  have hi := hz.summable.of_nonneg_of_le hn (fun i ↦ (hx i).1)
  have hm := (hi.hasSum.add hu).mul_left 4
  have hh := ht.summable.tsum_le_tsum (fun i ↦ (hx i).2) hm.summable
  have hy := hi.tsum_le_tsum (fun i ↦ (hx i).1) hz.summable
  have hh' := ht.tsum_eq.symm.trans_le (hh.trans_eq hm.tsum_eq)
  have hy' := hy.trans_eq hz.tsum_eq
  have hw := mul_le_mul_of_nonneg_left (add_le_add ha' hb') (sq_nonneg e⁻¹)
  refine ⟨hi,hh'.trans ?_,hy'.trans ?_⟩ <;>
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (by norm_num)

end CoulombBEC
