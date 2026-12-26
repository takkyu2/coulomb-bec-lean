module

public import CoulombBEC.StepOverlap
public import CoulombBEC.SpatialSteps

/-!
# Iterating the one-step bound without a factor of the total volume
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
variable {h : J → ℝ} {r C : ℝ}

def spatialMean (ℓ : ℝ) (a : J → Site) (μ h : J → ℝ) (r : ℝ) (x : Site) :=
  ∑ y, μ y * reached ℓ r (x - a y) * h y

def MeanAt (ℓ : ℝ) (a : J → Site) (μ h : J → ℝ) (r C : ℝ) :=
  ∀ y, spatialMean ℓ a μ h r (a y) ≤ C * h y

def doubledMean (C : ℝ) := C^2 / innerVolume 1
def farMean := doubledMean (doubledMean (2*linkScale))

theorem doubled_pos (hc : 0 < C) : 0 < doubledMean C :=
  div_pos (sq_pos_of_pos hc) (innerVolume_pos zero_lt_one)

theorem farMean_pos : 0 < farMean :=
  doubled_pos (doubled_pos (mul_pos (by norm_num) linkScale_pos))

theorem MeanAt.double (he : MeanAt b.side a μ h r C) (m : SpatialRule b s a μ)
    (hh : ∀ z, 0 ≤ h z) (hr : r ≤ 16) (hc : 0 < C) :
    MeanAt b.side a μ h (2*r-2) (doubledMean C) := by
  intro y
  unfold doubledMean
  rw [div_mul_eq_mul_div,le_div_iff₀ (innerVolume_pos zero_lt_one)]
  calc
    _ ≤ ∑ u, μ u * reached b.side r (a y-a u) * spatialMean b.side a μ h r (a u) := by
      simp only [spatialMean,mul_sum,sum_mul]
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun z _ ↦ ?_
      have ht := mul_le_mul_of_nonneg_right (reach_overlap m hr (a y) (a z))
        (mul_nonneg (m.pos z).le (hh z))
      rw [sum_mul] at ht
      refine le_trans ?_ (ht.trans ?_)
      · exact le_of_eq (by ring)
      exact le_of_eq (sum_congr rfl fun u _ ↦ by ring)
    _ ≤ ∑ u, μ u * reached b.side r (a y-a u) * (C * h u) :=
      sum_le_sum (fun u _ ↦ mul_le_mul_of_nonneg_left (he u)
        (mul_nonneg (m.pos u).le (reached_nn ..)))
    _ = C * spatialMean b.side a μ h r (a y) := by
      rw [spatialMean,mul_sum]
      exact sum_congr rfl fun u _ ↦ by ring
    _ ≤ C ^ 2 * h y := by
      rw [pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_left (he y) hc.le

theorem MeanAt.extend (he : MeanAt b.side a μ h 8 (2*linkScale)) (m : SpatialRule b s a μ)
    (hh : ∀ z, 0 ≤ h z) : MeanAt b.side a μ h 26 farMean := by
  have hc := mul_pos (by norm_num : (0:ℝ)<2) linkScale_pos
  have h1 := he.double m hh (by norm_num) hc
  have h2 := h1.double m hh (by norm_num) (doubled_pos hc)
  norm_num only at h2
  exact h2

end CoulombBEC
