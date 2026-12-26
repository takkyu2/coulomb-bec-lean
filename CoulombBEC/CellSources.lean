module

public import CoulombBEC.SpatialCutoff

/-!
# A source in the unit ball of each selected region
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
variable {t : Finset Site} {p : Pricing}

def cellSource (b : Box) (a : J → Site) (μ : J → ℝ) (R : ℝ) (t : Finset Site) (y : J) :=
  b.density/R * (μ y * hitsNear b.side 1 t (a y))

def cellCut (b : Box) (a : J → Site) (R : ℝ) (t : Finset Site) (y : J) :=
  shade b.side R t (a y)

def sourceStrength (R : ℝ) := innerVolume 1 / R

theorem strength_pos (hr : 0 < R) : 0 < sourceStrength R :=
  div_pos (innerVolume_pos zero_lt_one) hr

omit [Fintype J] in
theorem source_cut (ht : Spaced b.side R t) (hr : 8 ≤ R) (a : J → Site) (μ : J → ℝ) (y : J) :
    cellCut b a R t y * cellSource b a μ R t y = cellSource b a μ R t y := by
  rw [cellCut,cellSource,mul_left_comm,mul_left_comm (shade ..) (μ y),ht.shade_hits b.side_pos hr]

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem source_nn (hr : 0 < R) (t : Finset Site) (y : J) : 0 ≤ cellSource b a μ R t y :=
  mul_nonneg (div_pos b.density_pos hr).le
    (mul_nonneg (m.pos y).le (sum_nonneg (fun _ _ ↦ reached_nn ..)))

theorem source_bound (ht : Spaced b.side R t) (hr : 8 ≤ R) (y : J) :
    cellSource b a μ R t y ≤ b.density * μ y / R := by
  rw [cellSource,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (m.pos y).le
    (ht.count b.side_pos (by linarith) _)) (div_pos b.density_pos (by linarith)).le

theorem source_cap (ht : Spaced b.side R t) (hr : 8 ≤ R) (y : J) :
    cellSource b a μ R t y ≤ b.density * μ y :=
  (m.source_bound ht hr y).trans
    (div_le_self (mul_pos b.density_pos (m.pos y)).le (by linarith))

theorem source_lower (hr : 0 < R) (t : Finset Site) :
    sourceStrength R * b.density * (t.card:ℝ) ≤ ∑ y, cellSource b a μ R t y := by
  simp only [cellSource,hitsNear,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _z ∈ t, b.density/R * innerVolume 1 := by
      rw [sum_const,nsmul_eq_mul,sourceStrength]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun z _ ↦ ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((m.low zero_lt_one (by simp [sampleRadii]) z).trans ?_)
        (div_pos b.density_pos hr).le
      exact le_of_eq (sum_congr rfl fun y _ ↦ by rw [reached_flip])

theorem source_pos (hr : 0 < R) (ht : t.Nonempty) :
    ∃ y, 0 < cellSource b a μ R t y := by
  have hc : 0 < (t.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  have hp := (mul_pos (mul_pos (strength_pos hr) b.density_pos) hc).trans_le
    (m.source_lower hr t)
  by_contra! h
  exact hp.not_ge (sum_nonpos fun y _ ↦ h y)

end SpatialRule

end CoulombBEC
