module

public import CoulombBEC.FrequencyBudget

/-!
# Limit of the field error at the scaled smoothing radius
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

variable (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (w : Lens b p R r)

include h hl hd w

theorem finite_bound (hp : p ≠ 0) (hu : energy b.side p ≤ P^2)
    (hP : (radius (r*b.side) p)⁻¹ ≤ (P/r)^2) :
    shiftForm b.side (form b.side ψ) (finiteDiff b (R/r) P p ψ) (finiteDiff b (R/r) P p ψ) ≤
    mismatch b R r p := by
  let a := 1 - smoothFactor b.side (R/r) p
  have hh : finiteDiff b (R/r) P p ψ =
      finiteRest b (R/r) P p ψ + (-a) • densityMode p ψ := by
    rw [finiteDiff,finite_split b (R/r) P hp,finiteFactor,ite_eq_left hu]
    ext x
    simp only [a,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hx := h.1.finiteRest (R/r) P p
  have hy := h.1.density p
  have hm := h.bottom.nonneg (hx.add (hy.scalar a))
  rw [shiftForm_square b.side_pos hy hx,signed_fsum h.eigen (Or.inl h.even)] at hm
  rw [hh,shiftForm_square b.side_pos hy hx,signed_fsum h.eigen (Or.inl h.even),mismatch]
  have ha : a^2 ≤ (energy b.side p * (R/r)^2 * coreError)^2 :=
    sq_le_sq.mpr ((smoothFactor_close w.size b.side p).trans (le_abs_self _))
  have he := rest h hl hd w hp hP
  have hn := mul_nonneg b.num_pos.le (energy_nonneg b.side p)
  linarith only [hm,he,mul_le_mul_of_nonneg_right ha hn]

theorem difference_sum (hp : p ≠ 0) (hc : Complete b S) :
    Summable (fun i : S ↦ gap b ψ i.val * tailDifference b (R/r) p ψ i.val ^ 2) ∧
      ∑' i : S, gap b ψ i.val * tailDifference b (R/r) p ψ i.val ^ 2 ≤ mismatch b R r p := by
  refine spectral_closed (ι := S) (f := fun i ↦ gap b ψ i.val * tailDifference b (R/r) p ψ i.val ^ 2)
    (F := fun P i ↦ gap b ψ i.val * dot i.val (finiteDiff b (R/r) P p ψ)^2)
    (fun i ↦ mul_nonneg (h.gap_nonneg hc.1 i) (sq_nonneg _))
    (fun i ↦ ((finiteDiff_limit h.eigen.regular (hc.1.eigen i).1 w.size p).pow 2).const_mul (gap b ψ i.val)) ?_
  filter_upwards [eventually_ge_atTop (radius b.side p),
    eventually_ge_atTop (Real.sqrt (radius (r*b.side) p)⁻¹ * r)] with P hP hP'
  have hL : (radius (r*b.side) p)⁻¹ ≤ (P/r)^2 := by
    have hx := (le_div_iff₀ w.pos).mpr hP'
    simpa only [Real.sq_sqrt (inv_nonneg.mpr (radius_nonneg _ _))] using
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2)
  intro s
  obtain ⟨hf,hb⟩ := h.finiteDiff_reg (R/r) P p
  have ht := hc.energy_parseval h hf hb
  have hu : energy b.side p ≤ P^2 := pow_le_pow_left₀ (norm_nonneg _) hP _
  exact (ht.summable.sum_le_tsum s (fun i _ ↦
    mul_nonneg (h.gap_nonneg hc.1 i) (sq_nonneg _))).trans
      (ht.tsum_eq.trans_le (finite_bound h hl hd w hp hu hL))

end Zoom

end CoulombBEC
