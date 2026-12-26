module

public import CoulombBEC.RegularSpectrum
public import CoulombBEC.DensityForce

/-!
# The part of the spectral residual carried by the short-range potential alone
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ z : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {P : ℝ}

def singularLine (b : Box) (P : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  4 * (potentialBracket b p ψ z - regularBracket b P p ψ z) +
    gap b ψ z * (forceForm b p ψ z - dot z (densityForce b P p ψ))

def singularTerm (b : Box) (P : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  singularLine b P p ψ z ^ 2 / gap b ψ z / (gap b ψ z + peak b.side p)^2

def singularSum (b : Box) (P : ℝ) (p : Wave) (ψ : Amp b.N) (S : Set (Amp b.N)) :=
  ∑' i : S, singularTerm b P p ψ i.val

theorem Ground.singular_line (h : Ground b ψ) (hs : Family b S) (P : ℝ) (p : Wave)
    (i : S) :
    resolved b P p ψ i.val + singularLine b P p ψ i.val =
      gap b ψ i.val * shortStress b P p ψ i.val := by
  rw [resolved,singularLine,shortStress,gap]
  linear_combination -h.stress_identity (hs.eigen i) p

theorem inverse_line {w e a b c : ℝ} (hw : 0 ≤ w) (he : 0 < e)
    (h : b + c = w * a) :
    c^2/w/(w+e)^2 ≤ 2 * (filteredWeight e w * a^2 + e⁻¹^2 * (b^2/w)) ∧
    filteredWeight e w * a^2 ≤ 2 * (c^2/w/(w+e)^2 + e⁻¹^2 * (b^2/w)) := by
  have hx : b^2/w/(w+e)^2 ≤ e⁻¹^2 * (b^2/w) := by
    rw [inv_pow,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [mul_nonneg hw he.le])
  have ht : filteredWeight e w * a^2 = (b+c)^2/w/(w+e)^2 := by
    rcases hw.eq_or_lt with hz|hz
    · simp [← hz,filteredWeight]
    · rw [h,filteredWeight]
      field_simp
  rw [ht]
  have hu {x y : ℝ} (hh : x ≤ y) : x/w/(w+e)^2 ≤ y/w/(w+e)^2 :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hw) (sq_nonneg _)
  constructor
  · have hh := hu (sq_sub_bound (b+c) b)
    rw [add_sub_cancel_left] at hh
    linear_combination hh + 2*hx
  · linear_combination hu (sq_sum_bound b c) + 2*hx

theorem singular_bound (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ P^2) :
    Summable (fun i : S ↦ singularTerm b P p ψ i.val) ∧
    stressSum b P p ψ S ≤ 2 * (singularSum b P p ψ S +
      (peak b.side p)⁻¹^2 * resolvedCost b P p ψ) := by
  obtain ⟨ht,_⟩ := spread_residual h hc hl hp hP hd hu
  obtain ⟨hv,hv'⟩ := resolved_spectral h hc.1 hl ((one_le_pow₀ hP).trans hd) hp
    (zero_lt_one.trans_le hP)
  have hx := hv.hasSum.mul_left ((peak b.side p)⁻¹^2)
  have hh (i : S) := inverse_line (show 0 ≤ gap b ψ i.val from h.gap_nonneg hc.1 i)
    (peak_pos b.side p) (h.singular_line hc.1 P p i)
  have ha : Summable (fun i : S ↦ singularTerm b P p ψ i.val) :=
    ((ht.hasSum.add hx).mul_left 2).summable.of_nonneg_of_le
      (fun i ↦ div_nonneg (div_nonneg (sq_nonneg _) (h.gap_nonneg hc.1 i)) (sq_nonneg _))
      (fun i ↦ (hh i).1)
  refine ⟨ha,?_⟩
  have hy := (ha.hasSum.add hx).mul_left 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hv' (sq_nonneg _))) (by norm_num))
  unfold singularSum stressSum
  rw [← hy.tsum_eq]
  exact ht.tsum_le_tsum (fun i ↦ (hh i).2) hy.summable

end CoulombBEC
