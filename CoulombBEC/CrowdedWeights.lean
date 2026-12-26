module

public import CoulombBEC.NeighborWeights

/-!
# Summing the suppressed intensities over a ball of diameter at most half the interaction radius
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

def localHits (b : Box) (r : ℝ) (x : Site) (X : Torus b.N) :=
  ∑ j, reached b.side r (site X j-x)

def localRate (b : Box) (r : ℝ) (A : Fin b.N → ℝ) (x : Site) (X : Torus b.N) :=
  ∑ j, A j^2 * reached b.side r (site X j-x)

theorem local_compare (hs : 0 < s) (hi : siteRadius b.side (site X i-x) ≤ s/4) :
    localHits b (s/4) x X ≤ 1 + ∑ j, neighborBump b s i j X ^ 2 := by
  unfold localHits
  rw [← sum_erase_add _ _ (mem_univ i),add_comm]
  refine add_le_add (reached_le_one ..) ?_
  refine le_trans (sum_le_sum (s:=univ.erase i) ?_) (sum_le_sum_of_subset_of_nonneg
    (erase_subset i univ) (fun _ _ _ ↦ sq_nonneg _))
  intro j hj
  unfold reached
  split
  next hz =>
    have ht : sep b.side i j X ≤ s/2 := by
      unfold sep relativeSite
      linarith only [hi,hz,siteRadius_sub b.side_pos (site X i) (site X j) x]
    rw [neighborBump,ite_eq_right (mem_erase.mp hj).1,bump_value b.side_pos hs,
      cut_one hs (show 0 ≤ sep b.side i j X from radius_nn b.side_pos _) ht,one_pow]
  · exact sq_nonneg _

theorem rate_per_label (hs : 0 < s) (hu : 0 < u) (hd : 0 < δ) (hd' : δ ≤ b.density)
    (hi : siteRadius b.side (site X i-x) ≤ s/4) :
    intensity b s u δ X i ^ 2 * localHits b (s/4) x X ≤ b.density * (u/δ) := by
  have ht := div_pos hd b.density_pos
  have hp := suppressor_pos ht.le (neighborBump b s i) X
  have he : δ/b.density * localHits b (s/4) x X ≤
      suppressor (δ/b.density) (neighborBump b s i) X := by
    refine (mul_le_mul_of_nonneg_left (local_compare hs hi) ht.le).trans ?_
    rw [mul_add,mul_one,suppressor]
    exact add_le_add (div_le_one_of_le₀ hd' b.density_pos.le) le_rfl
  rw [intensity,tapWeight_sq hu.le ht.le,div_mul_eq_mul_div,div_le_iff₀ hp]
  have hf := mul_le_mul_of_nonneg_left he (mul_pos b.density_pos (div_pos hu hd)).le
  rw [← mul_assoc,show b.density * (u/δ) * (δ/b.density) = u by
    have := b.density_pos
    field_simp] at hf
  exact hf

theorem rate_small (hs : 0 < s) (hu : 0 < u) (hd : 0 < δ) (hd' : δ ≤ b.density)
    (x : Site) (X : Torus b.N) :
    localRate b (s/4) (intensity b s u δ X) x X ≤ b.density * (u/δ) := by
  by_cases hx : ∀ i, ¬ siteRadius b.side (site X i-x) ≤ s/4
  · simp only [localRate,reached,ite_eq_right (hx _),mul_zero,sum_const_zero]
    exact (mul_pos b.density_pos (div_pos hu hd)).le
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  have hp : 0 < localHits b (s/4) x X := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f:=fun j ↦ reached b.side (s/4) (site X j-x))
      (fun _ _ ↦ reached_nn ..) (mem_univ i))
    simp [reached,hi]
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [localRate,sum_mul]
  conv_rhs => rw [localHits,mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [mul_right_comm]
  by_cases hj : siteRadius b.side (site X j-x) ≤ s/4
  · exact mul_le_mul_of_nonneg_right (rate_per_label hs hu hd hd' hj) (reached_nn ..)
  simp [reached,hj]

end CoulombBEC
