module

public import CoulombBEC.UnitBallWeights
public import CoulombBEC.SpatialSteps

/-!
# A strictly positive residual conductance, for every particle configuration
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

def loadFactor (s : ℝ) := 2 * (2*cloudHeight 1)^2 * coverageRatio s
theorem loadFactor_pos (hs : 0 < s) : 0 < loadFactor s := by
  have := coverageRatio_pos hs
  have := cloudHeight_pos zero_lt_one
  unfold loadFactor
  positivity

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem matrix_cap (X : Torus b.N) (A : Fin b.N → ℝ) (y z : J) :
    2 * tapMatrix A (unitOrbit b a μ X) y z ≤
      2 * (2*cloudHeight 1)^2 * μ y * μ z * localRate b 1 A (a y) X := by
  rw [tapMatrix,localRate,mul_sum,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hz := (m.orbit_bound X i z).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (m.pos z).le (reached_le_one ..))
      (mul_pos (by norm_num) (cloudHeight_pos zero_lt_one)).le)
  rw [mul_pow]
  have hy := mul_le_mul_of_nonneg_left (m.orbit_bound X i y) (sq_nonneg (A i))
  have he := mul_le_mul hy hz (sq_nonneg _) ((mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hy)
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

theorem matrix_far (X : Torus b.N) (A : Fin b.N → ℝ) {y z : J}
    (he : ¬ siteRadius b.side (a y-a z) ≤ 8) :
    tapMatrix A (unitOrbit b a μ X) y z = 0 := by
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hy : unitOrbit b a μ X i y = 0
  · simp [hy]
  by_cases hz : unitOrbit b a μ X i z = 0
  · simp [hz]
  have h := siteRadius_sub b.side_pos (a y) (a z) (site X i)
  rw [radius_flip _ (a y) (site X i),radius_flip _ (a z) (site X i)] at h
  exact (he (by linarith only [h,m.orbit_near hy,m.orbit_near hz])).elim

theorem reserve (k : LightWalk b R κ) (hu : 0 < u) (hd : 0 < δ) (hd' : δ ≤ b.density)
    (hc : loadFactor s * (u/δ) ≤ cloudHeight 16) (X : Torus b.N) (y z : J) :
    2 * tapMatrix (intensity b s u δ X) (unitOrbit b a μ X) y z < links b a μ κ y z := by
  by_cases ht : siteRadius b.side (a y-a z) ≤ 8
  · refine lt_of_le_of_lt ((m.matrix_cap X _ y z).trans ?_) (m.links_local k y z ht)
    have hp := m.pos y
    have hq := m.pos z
    refine (mul_le_mul_of_nonneg_left (m.rate_unit hu hd hd' (a y) X)
      (by positivity)).trans ?_
    unfold loadFactor at hc
    linarith only [mul_le_mul_of_nonneg_left hc (mul_pos (mul_pos b.density_pos hp) hq).le]
  rw [m.matrix_far X _ ht,mul_zero]
  exact m.links_pos k y z

theorem taps (k : LightWalk b R κ) (hu : 0 < u) (hd : 0 < δ) (hd' : δ ≤ b.density)
    (hc : loadFactor s * (u/δ) ≤ cloudHeight 16) (hf : ∀ y, 0 ≤ f y) (hp : ∃ y, 0 < f y) :
    TapFamily b.side (links b a μ κ) f (intensity b s u δ) (unitOrbit b a μ) where
  rate := intensity_smooth m.short (m.small.trans m.rad1) hd u
  cloud := m.orbit_smooth
  net X := ⟨links_symm b a μ κ,hf,hp,⟨⟨0,b.particles⟩,intensity_pos hu hd _ _⟩,
    m.orbit_mass X,m.reserve k hu hd hd' hc X⟩

end SpatialRule

end CoulombBEC
