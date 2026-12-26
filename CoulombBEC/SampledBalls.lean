module

public import CoulombBEC.SpatialRule

/-!
# Deterministic lower and upper masses for the finite torus rule
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant

def innerVolume (R : ℝ) := (1/2) / cloudHeight R
def outerVolume := 2 / cloudHeight 40

theorem innerVolume_pos (hr : 0 < R) : 0 < innerVolume R :=
  div_pos (by norm_num) (cloudHeight_pos hr)

theorem outerVolume_pos : 0 < outerVolume :=
  div_pos (by norm_num) (cloudHeight_pos (by norm_num))

theorem reached_le_one (ℓ R : ℝ) (x : Site) : reached ℓ R x ≤ 1 := by
  unfold reached
  split <;> norm_num

theorem reached_flip (ℓ R : ℝ) (x y : Site) : reached ℓ R (x-y) = reached ℓ R (y-x) := by
  unfold reached
  rw [← siteRadius_neg ℓ (x-y),neg_sub]

theorem radius_flip (ℓ : ℝ) (x y : Site) : siteRadius ℓ (x-y) = siteRadius ℓ (y-x) := by
  rw [← siteRadius_neg,neg_sub]

theorem smear_support (hr : 0 < R) (ℓ : ℝ) (x : Site) :
    smearKernel ℓ R x ≤ cloudHeight R * reached ℓ R x := by
  unfold reached
  split
  · rw [mul_one]; exact (smear_bounds hr ℓ x).2
  next hx => rw [smearKernel,smearRad_far hr (le_of_not_ge hx),mul_zero]

theorem smear_inside (hl : 0 < ℓ) (hr : 0 < R) (x : Site) :
    cloudHeight R * reached ℓ (R/2) x ≤ smearKernel ℓ R x := by
  unfold reached
  split
  next hx => rw [mul_one,smearKernel,smearRad_near hr (radius_nn hl x) hx]
  · rw [mul_zero]; exact (smear_bounds hr ℓ x).1

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem low (hr : 0 < R) (hR : R ∈ sampleRadii s) (x : Site) :
    innerVolume R ≤ ∑ y, μ y * reached b.side R (x-a y) := by
  rw [innerVolume,div_le_iff₀ (cloudHeight_pos hr),sum_mul]
  refine (m.norm R hR x).1.trans (sum_le_sum fun y _ ↦ ?_)
  rw [mul_assoc,mul_comm (reached ..)]
  exact mul_le_mul_of_nonneg_left (smear_support hr _ _) (m.pos y).le

theorem high (hR : R ≤ 20) (x : Site) :
    ∑ y, μ y * reached b.side R (x-a y) ≤ outerVolume := by
  have h40 : 0 < (40:ℝ) := by norm_num
  rw [outerVolume,le_div_iff₀ (cloudHeight_pos h40),sum_mul]
  refine le_trans (sum_le_sum (s:=univ) ?_) (m.norm 40 (by simp [sampleRadii]) x).2
  intro y _
  rw [mul_assoc,mul_comm (reached ..)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (reached_mono (fun ht ↦ by linarith only [hR,ht])) (cloudHeight_pos h40).le).trans
      (smear_inside b.side_pos h40 _)) (m.pos y).le

theorem rad1 : 1 < b.side/2 := by linarith only [m.large]
theorem rad2 : 2 < b.side/2 := by linarith only [m.large]
theorem rad16 : 16 < b.side/2 := by linarith only [m.large]

theorem norm1 (x : Site) :
    1/2 ≤ sampleMass b.side a μ 1 x ∧ sampleMass b.side a μ 1 x ≤ 2 :=
  m.norm 1 (by simp [sampleRadii]) x

theorem norm16 (x : Site) :
    1/2 ≤ sampleMass b.side a μ 16 x ∧ sampleMass b.side a μ 16 x ≤ 2 :=
  m.norm 16 (by simp [sampleRadii]) x

end SpatialRule

end CoulombBEC
