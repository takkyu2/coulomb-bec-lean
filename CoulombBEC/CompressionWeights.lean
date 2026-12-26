module

public import CoulombBEC.Compression

/-!
# The marked fourth-order estimate for the compression field
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {x : ScalePoint N} {V : VectorWave N} {u : Axis N → ℝ}

namespace ScalePoint

theorem mark_p_le (x : ScalePoint N) {F : FieldFn N} (hf : BoxSmooth x.side F)
    (a b : Axis N) (n : ℕ) : x.mark b n (pD x.side a F) ≤ x.mark b (n+1) F / x.r :=
  (single_le_sum (f := fun k ↦ x.mark b n (pD x.side k F)) (fun _ _ ↦ x.mark_nn _ _ _)
    (mem_univ a)).trans (x.psum_mark hf b n)

theorem compression_row (x : ScalePoint N) {F : FieldFn N} (hf : BoxSmooth x.side F)
    (a c : Axis N) :
    ∑ k, ‖pD x.side c (pD x.side k (pD x.side k (pD x.side a F))) x.pos‖ ≤
      x.mark c 4 F / x.r^4 := by
  have hp := x.hr
  refine (sum_le_sum (s := univ) fun k _ ↦ x.pmark (((hf.p a).p k).p k) c 0).trans ?_
  rw [← sum_div]
  have he := sum_le_sum (s := univ) fun k _ ↦ x.mark_p_le ((hf.p a).p k) k c 1
  rw [← sum_div] at he
  refine (div_le_div_of_nonneg_right (he.trans (div_le_div_of_nonneg_right
    ((x.psum_mark (hf.p a) c 2).trans (div_le_div_of_nonneg_right (x.mark_p_le hf a c 3) hp.le))
    hp.le)) hp.le).trans_eq ?_
  ring

theorem compression_bound (x : ScalePoint N) (hv : ∀ a, BoxSmooth x.side (V a)) (c : Axis N) :
    ‖compress x.side V c x.pos‖ ≤ (∑ a, x.mark c 4 (V a)) / x.r^4 := by
  simp only [compress,Finset.sum_apply]
  rw [sum_div]
  exact (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans
    (x.compression_row (hv a) a c))

end ScalePoint

theorem VectorWeights.compress_bound (h : VectorWeights x V u) (c : Axis N) :
    ‖compress x.side V c x.pos‖ ≤ u c / x.r^2 := by
  have hp := x.hr
  exact (x.compression_bound h.smooth c).trans ((div_le_div_of_nonneg_right
    (h.mark c) (by positivity)).trans_eq (by field_simp))

theorem compressed_opposite {F : Three → FieldFn N} (x : ScalePoint N)
    (i j : Fin N) {C : ℝ} (hc : 0 ≤ C) (hs : ∀ a, BoxSmooth x.side (F a))
    (hv : ∀ a, x.size 4 (F a) ≤ C) (c : Axis N) :
    ‖compress x.side (opposite i j F) c x.pos‖ ≤ (6*C) / x.r^4 := by
  refine (x.compression_bound (V := opposite i j F) (fun a ↦ (hs a.2).scale (pairSign i j a.1:ℂ)) c).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pairSign_axes i j) hc)
  rw [sum_mul]
  refine sum_le_sum fun a _ ↦ ?_
  rw [opposite,(x.weights_scale (hs a.2) _ _).2,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((x.mark_le c _ _).trans (hv _)) (abs_nonneg _)

end CoulombBEC
