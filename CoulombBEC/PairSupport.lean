module

public import CoulombBEC.SparseStrain

/-!
# Pointwise restriction of the total displacement and its derivatives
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

theorem val_near (X : Torus b.N) (a : Axis b.N) :
    (combinePairs b W h.smooth).val a X = ∑ e ∈ nearSet b.side σ δ X, W e a X := by
  classical
  simp only [combinePairs,StrainJet.combine,vectorJet,Finset.sum_apply]
  exact (sum_subset (filter_subset _ _) fun e he hn ↦ (h.off X e he hn a).eq_of_nhds).symm

theorem d_near (X : Torus b.N) (a c : Axis b.N) :
    (combinePairs b W h.smooth).d a c X =
      ∑ e ∈ nearSet b.side σ δ X, pD b.side c (W e a) X := by
  classical
  simp only [combinePairs,StrainJet.combine,vectorJet,Finset.sum_apply]
  refine (sum_subset (filter_subset _ _) fun e he hn ↦ ?_).symm
  simpa only [pD_zero,Pi.zero_apply] using (pD_congr (h.off X e he hn a) b.side c).eq_of_nhds

theorem dd_near (X : Torus b.N) (a c k : Axis b.N) :
    (combinePairs b W h.smooth).dd a c k X =
      ∑ e ∈ nearSet b.side σ δ X, pD b.side k (pD b.side c (W e a)) X := by
  classical
  simp only [combinePairs,StrainJet.combine,vectorJet,Finset.sum_apply]
  refine (sum_subset (filter_subset _ _) fun e he hn ↦ ?_).symm
  simpa only [pD_zero,Pi.zero_apply] using
    (pD_congr (pD_congr (h.off X e he hn a) b.side c) b.side k).eq_of_nhds

theorem value (hL : 0 ≤ L) (X : Torus b.N) (a : Axis b.N) :
    ‖(combinePairs b W h.smooth).val a X‖ ≤ L * 1536 * δ^2 := by
  have hf := nearSet_family b.side σ δ X
  rw [h.val_near]
  refine (norm_sum_le _ _).trans ?_
  have he (e) (he : e ∈ nearSet b.side σ δ X) :
      ‖W e a X‖ ≤ L * influence b.side X e a.1 * δ^2 := by
    have hh := h.estimates X e he (hf e he).1.pos
    exact (hh.value a).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hf e he).1.pos.le (hf e he).2 2) (hh.nn a))
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf.column _) hL) (sq_nonneg _)

theorem second (hL : 0 ≤ L) (X : Torus b.N) (a c k : Axis b.N) :
    ‖(combinePairs b W h.smooth).dd a c k X‖ ≤ L * 1536 := by
  have hf := nearSet_family b.side σ δ X
  rw [h.dd_near]
  refine (norm_sum_le _ _).trans ?_
  have he (e) (he : e ∈ nearSet b.side σ δ X) :
      ‖pD b.side k (pD b.side c (W e a)) X‖ ≤ L * influence b.side X e a.1 := by
    let x := pairScale b X e (hf e he).1.pos
    let T := dyadWeight x (W e)
    have hh := (h.estimates X e he (hf e he).1.pos).margins
    have ht : ‖pD b.side k (pD b.side c (W e a)) X‖ ≤ T a c k := x.val_le 1 _
    refine ht.trans (le_trans ?_ (hh.left a))
    exact (single_le_sum (f := T a c) (fun _ _ ↦ hh.nn _ _ _) (mem_univ k)).trans
      (single_le_sum (f := fun d ↦ ∑ l, T a d l)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ hh.nn _ _ _) (mem_univ c))
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hf.column _) hL

end LocalPairs

end CoulombBEC
