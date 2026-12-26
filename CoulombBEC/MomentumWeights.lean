module

public import CoulombBEC.TensorMargins

/-!
# Coordinate momentum derivatives inherit the absolute derivative estimates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {𝕂 : Type} [RCLike 𝕂] {U V : Torus N → 𝕂} {n : ℕ}

namespace ScalePoint

variable (x : ScalePoint N)

variable {F : FieldFn N}

theorem weights_p (hf : BoxSmooth x.side F) (a : Axis N) (n : ℕ) :
    x.size n (pD x.side a F) = x.size n (axisD x.side a F) ∧
    ∀ b, x.mark b n (pD x.side a F) = x.mark b n (axisD x.side a F) := by
  simpa [pD] using x.weights_scale (hf.d a) (-Complex.I) n

theorem psum (hf : BoxSmooth x.side F) (n : ℕ) :
    ∑ a, x.size n (pD x.side a F) ≤ x.size (n+1) F / x.r := by
  simp_rw [fun a ↦ (x.weights_p hf a n).1]
  exact x.dsum _ _

theorem psum_mark (hf : BoxSmooth x.side F) (b : Axis N) (n : ℕ) :
    ∑ a, x.mark b n (pD x.side a F) ≤ x.mark b (n+1) F / x.r := by
  simp_rw [fun a ↦ (x.weights_p hf a n).2 b]
  exact x.dsum_mark _ _ _

theorem pmark (hf : BoxSmooth x.side F) (b : Axis N) (n : ℕ) :
    x.size n (pD x.side b F) ≤ x.mark b (n+1) F / x.r := by
  rw [(x.weights_p hf b n).1]
  exact (le_div_iff₀' x.hr).mpr (x.mark_first _ _ _)

theorem psize (hf : BoxSmooth x.side F) (b : Axis N) (n : ℕ) :
    x.size n (pD x.side b F) ≤ x.size (n+1) F / x.r :=
  (x.pmark hf b n).trans (div_le_div_of_nonneg_right (x.mark_le _ _ _) x.hr.le)

theorem pp_sum (hf : BoxSmooth x.side F) (n : ℕ) :
    ∑ c, ∑ k, x.size n (pD x.side k (pD x.side c F)) ≤ x.size (n+2) F / x.r^2 := by
  refine (sum_le_sum (s := univ) fun c _ ↦ x.psum (hf.p c) n).trans ?_
  rw [← sum_div,sq,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (x.psum hf (n+1)) x.hr.le

theorem pp_left (hf : BoxSmooth x.side F) (c : Axis N) (n : ℕ) :
    ∑ k, x.size n (pD x.side k (pD x.side c F)) ≤ x.mark c (n+2) F / x.r^2 := by
  rw [sq,div_mul_eq_div_div]
  exact (x.psum (hf.p c) n).trans (div_le_div_of_nonneg_right (x.pmark hf c (n+1)) x.hr.le)

theorem pp_right (hf : BoxSmooth x.side F) (k : Axis N) (n : ℕ) :
    ∑ c, x.size n (pD x.side k (pD x.side c F)) ≤ x.mark k (n+2) F / x.r^2 := by
  refine (sum_le_sum (s := univ) fun c _ ↦ x.pmark (hf.p c) k n).trans ?_
  rw [← sum_div,sq,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (x.psum_mark hf k (n+1)) x.hr.le

end ScalePoint

end CoulombBEC
