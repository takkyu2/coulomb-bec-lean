module

public import CoulombBEC.CrowdedWeights

/-!
# Extending the intensity bound from close pairs to unit balls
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

def coverageRatio (s : ℝ) := outerVolume / innerVolume (s/4)

theorem coverageRatio_pos (hs : 0 < s) : 0 < coverageRatio s :=
  div_pos outerVolume_pos (innerVolume_pos (by positivity))

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem cover_unit (x v : Site) :
    reached b.side 1 (v-x) * innerVolume (s/4) ≤
      ∑ z, μ z * reached b.side 2 (x-a z) * reached b.side (s/4) (v-a z) := by
  have hs := m.short
  refine (mul_le_mul_of_nonneg_left (m.low (R:=s/4) (by positivity)
    (by simp [sampleRadii]) v) (reached_nn ..)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  rw [← mul_assoc,mul_comm _ (μ z)]
  by_cases hz : siteRadius b.side (v-a z) ≤ s/4
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (reached_mono ?_)
      (m.pos z).le) (reached_nn ..)
    intro hx
    have ht := siteRadius_sub b.side_pos x (a z) v
    rw [radius_flip _ x v,radius_flip _ (a z) v] at ht
    linarith only [ht,hx,hz,m.small]
  simp [reached,hz]

theorem rate_unit (hu : 0 < u) (hd : 0 < δ) (hd' : δ ≤ b.density)
    (x : Site) (X : Torus b.N) :
    localRate b 1 (intensity b s u δ X) x X ≤ coverageRatio s * (b.density * (u/δ)) := by
  have hs := m.short
  rw [coverageRatio,div_mul_eq_mul_div,le_div_iff₀ (innerVolume_pos (by positivity))]
  calc
    _ ≤ ∑ z, μ z * reached b.side 2 (x-a z) *
        localRate b (s/4) (intensity b s u δ X) (a z) X := by
      simp only [localRate,sum_mul,mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun i _ ↦ ?_
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (m.cover_unit x (site X i)) (sq_nonneg _)).trans ?_
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun z _ ↦ by ring)
    _ ≤ ∑ z, μ z * reached b.side 2 (x-a z) * (b.density * (u/δ)) :=
      sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (rate_small hs hu hd hd' _ _)
        (mul_nonneg (m.pos z).le (reached_nn ..))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (m.high (by norm_num) x)
        (mul_pos b.density_pos (div_pos hu hd)).le

end SpatialRule

end CoulombBEC
