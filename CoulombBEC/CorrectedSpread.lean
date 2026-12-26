module

public import CoulombBEC.LowerSpread

/-!
# Two inverse-energy bounds suffice for a correction with two excitation frequencies
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

theorem below_split {w e : ℝ} (hw : 0 ≤ w) (he : 0 < e) (h : w ≤ e) (u v : ℝ) :
    (u+w^2*v)^2/w/(w+e)^2 ≤ 2 * (e⁻¹^2 * (u^2/w) + e^2 * (v^2/w)) := by
  have hx : u^2/w/(w+e)^2 ≤ e⁻¹^2 * (u^2/w) := by
    rw [inv_pow,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ he.le (le_add_of_nonneg_left hw) _)
  have hy : (w^2*v)^2/w/(w+e)^2 ≤ e^2 * (v^2/w) := by
    rw [mul_pow,mul_div_assoc,div_le_iff₀ (by positivity : 0 < (w+e)^2),
      mul_right_comm (e^2),← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
      (show w^2 ≤ e*(w+e) by nlinarith [mul_nonneg hw he.le]) _) (by positivity)
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (sq_sum_bound _ _)
    hw) (sq_nonneg _)).trans ?_
  linear_combination 2*hx + 2*hy

theorem below_core {w e x r c d u v : ℝ} (hw : 0 ≤ w) (he : 0 < e)
    (h : r + c = w * ((w^2 - e^2) * x - d)) (hz : c = u + w^2*v) :
    belowPeak e w x ≤ 4 * (2 * (e⁻¹^2 * (u^2/w) + e^2 * (v^2/w)) +
      e⁻¹^2 * (r^2/w + w*d^2)) := by
  unfold belowPeak
  split
  · rename_i hh
    refine (radial_algebra hw he h).2.trans ?_
    rw [hz]
    exact mul_le_mul_of_nonneg_left (add_le_add (below_split hw he hh u v) le_rfl) (by norm_num)
  positivity

variable {b : Box} {ψ : Amp b.N} {p : Wave} {S : Set (Amp b.N)} {R : ℝ}

def inverseExpense (b : Box) (ψ : Amp b.N) (S : Set (Amp b.N)) (U : S → ℝ) (C : ℝ) :=
  Summable (fun i : S ↦ U i ^ 2 / gap b ψ i.val) ∧
    ∑' i : S, U i ^ 2 / gap b ψ i.val ≤ C

theorem lowSpread_bound (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hp : p ≠ 0) (hr : 0 < R) (hs : R < b.side/2)
    {U V : S → ℝ} {A B : ℝ}
    (hu : inverseExpense b ψ S U A) (hv : inverseExpense b ψ S V B)
    (he : ∀ i : S, radialSource b R p ψ i.val = U i + gap b ψ i.val^2 * V i) :
    lowSpread b ψ p S ≤
      4 * (2 * ((peak b.side p)⁻¹^2 * A + peak b.side p^2 * B) + regularExpense b R p ψ) := by
  let e := peak b.side p
  obtain ⟨hx,hx'⟩ := tailResolved_spectral h hc.1 hl hd hp hr
  obtain ⟨hy,hy'⟩ := tailDifference_spectral h hc hl hd hp hr
  have ha := ((hu.1.hasSum.mul_left (e⁻¹^2)).add (hv.1.hasSum.mul_left (e^2))).mul_left 2
  have hb := (hx.hasSum.add hy.hasSum).mul_left (e⁻¹^2)
  have hh := hasSum_ordered (lowSpread_sum h hc hp) (fun i ↦
    below_core (h.gap_nonneg hc.1 i) (peak_pos _ _) (h.radial_line hc.1 hr hs p i) (he i))
    ((ha.add hb).mul_left 4)
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu.2 (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hv.2 (sq_nonneg _))) zero_le_two)
      (mul_le_mul_of_nonneg_left (add_le_add hx' hy') (sq_nonneg _))) (by norm_num))

theorem corrected_spread (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hr : 0 < R) (hs : R < b.side/2)
    {P M τ : ℝ} (hP : 1 ≤ P) (hd : P^11 ≤ b.density)
    (hm : energy b.side p ≤ M) (hM : M ≤ P^2) (ht : 0 < τ)
    {U V : S → ℝ} {A B : ℝ}
    (hu : inverseExpense b ψ S U A) (hv : inverseExpense b ψ S V B)
    (he : ∀ i : S, radialSource b R p ψ i.val = U i + gap b ψ i.val^2 * V i) :
    spread b ψ p S ≤ 6 * staticConstant * energy b.side p / b.density +
      τ * peak b.side p ^ 2 + 4 / τ *
        (2 * ((peak b.side p)⁻¹^2 * A + peak b.side p^2 * B) /
          (b.N * energy b.side p) + radialExpense b.density R P M) := by
  have hn := mul_pos b.num_pos (energy_pos b.side_pos hp)
  have hd' := (one_le_pow₀ hP).trans hd
  refine (mul_le_mul_iff_right₀ hn).mp ((mul_le_mul_iff_right₀ ht).mp ?_)
  refine (spread_from_low h hc hd' hp ht).trans ?_
  refine (add_le_add le_rfl ((lowSpread_bound h hc hl hd' hp hr hs hu hv he).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (regularExpense_rate h hl R hP hd hm hM))
      (by norm_num : (0:ℝ) ≤ 4)))).trans (le_of_eq ?_)
  generalize (b.N:ℝ)*energy b.side p = t at hn ⊢
  field_simp

end CoulombBEC
