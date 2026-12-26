module

public import CoulombBEC.SelectedCount
public import CoulombBEC.CellSources

/-!
# Controlling the charge flowing through a regional cutoff by the selected count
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
variable {t : Finset Site} {p : Pricing} {z : Site}

theorem wall_nn (b : Box) (R : ℝ) (t : Finset Site) (X : Torus b.N) (i : Fin b.N) :
    0 ≤ localWall b R t X i := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem wall_one (hr : 0 < R) (hz : z ∈ t) (hx : siteRadius b.side (site X i-z) ≤ R/2) :
    1 ≤ localWall b R t X i := by
  refine le_trans ?_ (single_le_sum (f:=fun y ↦ sampleBump b.side R i y X ^ 2)
    (fun _ _ ↦ sq_nonneg _) hz)
  rw [sampleBump,ballBump,cut_one hr (radius_nn b.side_pos _) hx,one_pow]

theorem shade_wall (ht : Spaced b.side R t) (hr : 8 ≤ R)
    (hx : siteRadius b.side (site X i-x) ≤ 1) :
    shade b.side R t x ≤ localWall b R t X i := by
  have hR : 0 < R := by linarith
  by_cases hh : shade b.side R t x = 0
  · rw [hh]; exact wall_nn ..
  obtain ⟨z,hz,he⟩ := shade_near hR hh
  refine (ht.shade_le b.side_pos hR x).trans (wall_one hR hz ?_)
  have h := siteRadius_sub b.side_pos (site X i) z x
  rw [radius_flip _ z x] at h
  linarith

theorem cutoff_at_label (m : SpatialRule b p.s a μ) (ht : Spaced b.side R t) (hr : 8 ≤ R)
    (X : Torus b.N) (i : Fin b.N) :
    intensity b p.s p.u p.δ X i^2 * tapValue (unitOrbit b a μ X) (cellCut b a R t) i ≤
      localWall b R t X i := by
  have he : tapValue (unitOrbit b a μ X) (cellCut b a R t) i ≤ localWall b R t X i := by
    conv_rhs => rw [← one_mul (localWall ..),← m.orbit_mass X i,sum_mul]
    refine sum_le_sum fun y _ ↦ ?_
    by_cases hy : unitOrbit b a μ X i y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (shade_wall ht hr (m.orbit_near hy)) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans (mul_le_of_le_one_left
    (wall_nn ..) ((intensity_le p.unit p.rate X i).trans p.small_u))

end CoulombBEC
