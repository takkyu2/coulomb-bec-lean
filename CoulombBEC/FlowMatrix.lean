module

public import CoulombBEC.PairSupport

/-!
# Dimension-free row and column sums of the displacement gradient
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {δ : ℝ}
variable {σ L : ℝ} {X : Torus b.N} {s : Finset (Fin b.N × Fin b.N)}
    {W : (Fin b.N × Fin b.N) → VectorWave b.N}

namespace LocalPairs
variable (h : LocalPairs b σ δ L W)
include h

theorem row (hL : 0 ≤ L) (hδ : 0 ≤ δ) (X : Torus b.N) (a : Axis b.N) :
    ∑ c, ‖(combinePairs b W h.smooth).d a c X‖ ≤ L * 1536 * δ := by
  have hf := nearSet_family b.side σ δ X
  simp_rw [h.d_near]
  refine (sum_le_sum (s := univ) fun c _ ↦ norm_sum_le _ _).trans ?_
  have he (e) (he : e ∈ nearSet b.side σ δ X) :
      ∑ c, ‖pD b.side c (W e a) X‖ ≤ L * influence b.side X e a.1 * δ := by
    have hh := h.estimates X e he (hf e he).1.pos
    exact (hh.first_row a).trans (mul_le_mul_of_nonneg_left (hf e he).2 (hh.nn a))
  rw [sum_comm]
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf.column _) hL) hδ

theorem col (hL : 0 ≤ L) (hδ : 0 ≤ δ) (X : Torus b.N) (c : Axis b.N) :
    ∑ a, ‖(combinePairs b W h.smooth).d a c X‖ ≤ L * 1536 * δ := by
  have hf := nearSet_family b.side σ δ X
  simp_rw [h.d_near]
  refine (sum_le_sum (s := univ) fun a _ ↦ norm_sum_le _ _).trans ?_
  have he (e) (he : e ∈ nearSet b.side σ δ X) :
      ∑ a, ‖pD b.side c (W e a) X‖ ≤ L * influence b.side X e c.1 * δ := by
    have hh := h.estimates X e he (hf e he).1.pos
    exact (hh.first_col c).trans (mul_le_mul_of_nonneg_left (hf e he).2 (hh.nn c))
  rw [sum_comm]
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf.column _) hL) hδ

theorem first (hL : 0 ≤ L) (hδ : 0 ≤ δ) (X : Torus b.N) (a c : Axis b.N) :
    ‖(combinePairs b W h.smooth).d a c X‖ ≤ L * 1536 * δ :=
  (single_le_sum (f := fun c ↦ ‖(combinePairs b W h.smooth).d a c X‖)
    (fun _ _ ↦ norm_nonneg _) (mem_univ c)).trans (h.row hL hδ X a)

theorem twist (X : Torus b.N) (F : VectorWave b.N)
    (hp : 0 < L) (hr : 0 < δ) :
    ∑ a, ‖(combinePairs b W h.smooth).twist F a X‖^2 ≤
      (2*(L*1536*δ)) * ((2*(L*1536*δ)) * ∑ c, ‖F c X‖^2) := by
  have hL := hp.le
  have hδ := hr.le
  let v := combinePairs b W h.smooth
  let w (a c) := ‖v.d a c X‖ + ‖v.d c a X‖
  have hw (c a) : 0 ≤ w c a := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have he (a) : ∑ c, w a c ≤ 2*(L*1536*δ) := by
    unfold w
    rw [sum_add_distrib,two_mul]
    exact add_le_add (h.row hL hδ X a) (h.col hL hδ X a)
  simp only [StrainJet.twist,Finset.sum_apply,Pi.add_apply,Pi.mul_apply]
  refine matrix_square (w := fun c a ↦ w a c) (fun _ _ _ ↦ hw _ _) (by positivity)
    (f := fun c ↦ ‖F c X‖) ?_ he ?_
  · intro c _ a
    exact (norm_add_le _ _).trans_eq (by simp only [norm_mul,w,v,add_mul])
  intro c _
  simp only [w,sum_add_distrib,two_mul]
  exact add_le_add (h.col hL hδ X c) (h.row hL hδ X c)

end LocalPairs

end CoulombBEC
