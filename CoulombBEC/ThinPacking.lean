module

public import CoulombBEC.ClosePlacement

/-!
# A covering estimate for a weighted count with too few close neighbors
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant

variable {b : Box} {s K A : ℝ} {X : Torus b.N} {w : Site → ℝ}

def packingFee (s K A : ℝ) := A*K*cloudHeight (s/2)*(1+4*A)

def ComparableWeight (ℓ K : ℝ) (w : Site → ℝ) :=
  ∀ x y : Site, siteRadius ℓ (x-y) ≤ 1 → w x ≤ K*w y

def spot (b : Box) (s : ℝ) (X : Torus b.N) (i : Fin b.N) (z : Site) :=
  smearKernel b.side (s/2) (site X i - z)

theorem spot_pos (hs : 0 < s) (i : Fin b.N) (z : Site) :
    0 ≤ spot b s X i z := (smear_bounds (half_pos hs) _ _).1

theorem spot_near (hs : 0 < s) {i : Fin b.N} {z : Site} (h : spot b s X i z ≠ 0) :
    siteRadius b.side (site X i - z) < s/2 :=
  lt_of_not_ge fun hx ↦ h (smearRad_far (half_pos hs) hx)

theorem spot_packing (hs : 0 < s) {i : Fin b.N} {z : Site} (h : spot b s X i z ≠ 0) :
    ∑ j, spot b s X j z ≤ cloudHeight (s/2)*(1 + closeWeight (closePair b s X) i) := by
  rw [← add_sum_erase _ (fun j ↦ spot b s X j z) (mem_univ i),mul_add,mul_one,closeWeight,mul_sum]
  refine add_le_add (smear_bounds (half_pos hs) _ _).2 (sum_le_sum fun j _ ↦ ?_)
  by_cases hj : spot b s X j z = 0
  · rw [hj]
    exact mul_nonneg (cloudHeight_pos (half_pos hs)).le (reached_nn ..)
  have hx : siteRadius b.side (relativeSite i j X) ≤ s := by
    refine (siteRadius_sub b.side_pos (site X i) (site X j) z).trans ?_
    linarith only [spot_near hs h,spot_near hs hj]
  rw [closePair,reached,ite_eq_left hx,mul_one]
  exact (smear_bounds (half_pos hs) _ _).2

theorem thin_packing (hs : 0 < s) (ht : s < 1) (hd : 1 ≤ b.density)
    (hk : 0 ≤ K) (ha : 0 ≤ A) (hw : ComparableWeight b.side K w) (hn : ∀ z, 0 ≤ w z)
    (X : Torus b.N) (z : Site) :
    ∑ i, (A*w (site X i) - (4*b.density)⁻¹ * (closeWeight (closePair b s X) i *
      w (site X i))) * spot b s X i z ≤ packingFee s K A * b.density * w z := by
  have hχ := cloudHeight_pos (half_pos hs)
  have hp := b.density_pos
  have hz := hn z
  have hr (i) : 0 ≤ (4*b.density)⁻¹ * (closeWeight (closePair b s X) i * w (site X i)) :=
    mul_nonneg (by positivity) (mul_nonneg (sum_nonneg fun _ _ ↦ reached_nn ..) (hn _))
  by_cases hg : ∃ i, spot b s X i z ≠ 0 ∧ closeWeight (closePair b s X) i < 4*b.density*A
  · obtain ⟨i,hi,hh⟩ := hg
    have hl := (spot_packing hs hi).trans (mul_le_mul_of_nonneg_left
      (show 1 + closeWeight (closePair b s X) i ≤ (1+4*A)*b.density by
        linarith only [hd,hh]) hχ.le)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ A*(K*w z))).trans_eq (by rw [packingFee]; ring))
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    by_cases hj : spot b s X j z = 0
    · rw [hj,mul_zero,mul_zero]
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ (hr j)).trans
      (mul_le_mul_of_nonneg_left (hw _ _ (by linarith only [spot_near hs hj,ht])) ha))
        (spot_pos hs j z)
  refine le_trans (sum_nonpos fun i _ ↦ ?_) (show 0 ≤ packingFee s K A*b.density*w z from
    by unfold packingFee; positivity)
  by_cases hi : spot b s X i z = 0
  · rw [hi,mul_zero]
  refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (spot_pos hs i z)
  rw [le_inv_mul_iff₀ (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_not_gt fun hh ↦ hg ⟨i,hi,hh⟩) (hn _)

end CoulombBEC
