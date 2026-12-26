module

public import CoulombBEC.LocalGain
public import CoulombBEC.Attenuation

/-!
# Smooth suppression of moves through locally crowded environments
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant
variable {i j : Fin b.N} {X : Torus b.N}
variable {f : J → ℝ} {κ : ℝ}
variable {u C L : ℝ}

def neighborBump (b : Box) (s : ℝ) (i j : Fin b.N) : Torus b.N → ℝ :=
  if j = i then fun _ ↦ 0 else scaledShape b.side s i j bumpShape

def intensity (b : Box) (s u δ : ℝ) (X : Torus b.N) (i : Fin b.N) :=
  tapWeight u (δ/b.density) (neighborBump b s i) X

theorem neighbor_smooth (hs : 0 < s) (hr : s < b.side/2) (i j : Fin b.N) :
    BoxSmooth b.side (neighborBump b s i j) := by
  unfold neighborBump
  split
  · exact BoxSmooth.const _ _
  exact bump_local.scaled b.side_pos hs hr _ _

theorem neighbor_le (hs : 0 < s) (i : Fin b.N) (X : Torus b.N) :
    ∑ j, neighborBump b s i j X ^ 2 ≤ closeWeight (closePair b s X) i := by
  rw [← sum_erase_add _ _ (mem_univ i)]
  have he : neighborBump b s i i X = 0 := by simp [neighborBump]
  rw [he,zero_pow (by decide),add_zero]
  refine sum_le_sum fun j hj ↦ ?_
  rw [neighborBump,ite_eq_right (mem_erase.mp hj).1,bump_value b.side_pos hs]
  exact ballBump_sq hs _

theorem neighbor_cost (hs : 0 < s) (hr : s < b.side/2) (i : Fin b.N) (X : Torus b.N) :
    ∑ j, realDir b.side (neighborBump b s i j) X ≤
      2*bumpExpense s * closeWeight (closePair b s X) i := by
  rw [← sum_erase_add _ _ (mem_univ i)]
  have he : realDir b.side (neighborBump b s i i) X = 0 := by
    simp [neighborBump,realDir,axisD_const]
  rw [he,add_zero,closeWeight,mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [neighborBump,ite_eq_right (mem_erase.mp hj).1]
  exact bump_gradient b.side_pos hs hr i j X

theorem intensity_smooth (hs : 0 < s) (hr : s < b.side/2) (hd : 0 < δ) (u : ℝ) (i : Fin b.N) :
    BoxSmooth b.side (fun X ↦ intensity b s u δ X i) :=
  tapWeight_smooth (div_pos hd b.density_pos).le (neighbor_smooth hs hr i) _

theorem intensity_pos (hu : 0 < u) (hd : 0 < δ) (X : Torus b.N) (i : Fin b.N) :
    0 < intensity b s u δ X i :=
  mul_pos (Real.sqrt_pos.mpr hu) (inv_pos.mpr (Real.sqrt_pos.mpr
    (suppressor_pos (div_pos hd b.density_pos).le _ _)))

theorem intensity_le (hu : 0 < u) (hd : 0 < δ) (X : Torus b.N) (i : Fin b.N) :
    intensity b s u δ X i ^2 ≤ u := by
  have ht := (div_pos hd b.density_pos).le
  rw [intensity,tapWeight_sq hu.le ht]
  exact div_le_self hu.le (suppressor_ge ht _ _)

theorem intensity_low (hs : 0 < s) (hu : 0 < u) (hd : 0 < δ) (X : Torus b.N) (i : Fin b.N) :
    u ≤ intensity b s u δ X i ^2 *
      (1+δ/b.density * closeWeight (closePair b s X) i) := by
  have ht := (div_pos hd b.density_pos).le
  rw [intensity,tapWeight_sq hu.le ht]
  conv_lhs => rw [← div_mul_cancel₀ u (suppressor_pos ht (neighborBump b s i) X).ne']
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (neighbor_le hs _ _) ht))
    (div_pos hu (suppressor_pos ht _ _)).le

theorem intensity_cost (hs : 0 < s) (hr : s < b.side/2) (hd : 0 < δ)
    (hc : 2*bumpExpense s ≤ C) (u : ℝ) (X : Torus b.N) (i : Fin b.N) :
    realDir b.side (fun Y ↦ intensity b s u δ Y i) X ≤
      δ/b.density*C*closeWeight (closePair b s X) i * intensity b s u δ X i ^ 2 := by
  have ht := (div_pos hd b.density_pos).le
  refine (tapWeight_cost b.side_pos ht (neighbor_smooth hs hr i) u X).trans ?_
  rw [mul_assoc (δ/b.density) C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((neighbor_cost hs hr i X).trans (mul_le_mul_of_nonneg_right hc
      (sum_nonneg fun _ _ ↦ reached_nn ..))) ht) (sq_nonneg _)

end CoulombBEC
