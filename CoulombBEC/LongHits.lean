module

public import CoulombBEC.PathEvents

/-!
# Domination of endpoint counts for particles with a long track
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] {b : Box} {τ R : ℝ}

theorem reached_half {ℓ : ℝ} (hl : 0 < ℓ) (hR : 0 ≤ R) (x : Site) :
    halfTail 3 R * reached ℓ R x ≤ halfTail 3 (siteRadius ℓ x) := by
  have hi := radius_nn hl x
  unfold reached
  split
  next hx =>
    rw [mul_one]
    unfold halfTail
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  next =>
    rw [mul_zero]
    exact (halfTail_pos _ hi).le

namespace PathGrid
variable (j : PathGrid b τ)

def short (y : j.Path) (i : Fin b.N) :=
  ShortTrip b.side j.dyadic (oneTrack y i)

def longHits (R : ℝ) (z : Site) (y : j.Path) :=
  ∑ i, flag (¬j.short y i) * reached b.side R (meshSite (j.finish y i) - z)

theorem longHits_le (hR : 0 ≤ R) (z : Q → Site) (y : j.Path) :
    halfTail 3 R * (∑ q, j.longHits R (z q) y) ≤
      farCount b.side j.dyadic (halfPile b.side 3 z) y := by
  unfold longHits farCount
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : j.short y i
  · simp only [flag_no (not_not.mpr hi),zero_mul,sum_const_zero,mul_zero]
    exact farMark_nn (halfPile_nn b.side_pos _ _) _
  · simp only [flag_yes hi,one_mul,farMark,ite_eq_right (show ¬ShortTrip b.side j.dyadic
      (oneTrack y i) from hi),halfPile,mul_sum]
    exact sum_le_sum fun q _ ↦ reached_half b.side_pos hR _

end PathGrid

def tripRate (R a : ℝ) := halfTail 3 R * a / 4

theorem tripRate_pos (hR : 0 ≤ R) {a : ℝ} (ha : 0 < a) : 0 < tripRate R a :=
  div_pos (mul_pos (halfTail_pos _ hR) ha) (by norm_num)

theorem long_threshold (j : PathGrid b τ) (hR : 0 ≤ R) (z : Q → Site)
    {a : ℝ} {y : j.Path} (hy : a*b.density*Fintype.card Q ≤ ∑ q, j.longHits R (z q) y) :
    4*tripRate R a*b.density*Fintype.card Q ≤
      farCount b.side j.dyadic (halfPile b.side 3 z) y := by
  refine le_trans ?_ (j.longHits_le hR z y)
  exact le_trans (le_of_eq (by unfold tripRate; ring))
    (mul_le_mul_of_nonneg_left hy (halfTail_pos 3 hR).le)

end CoulombBEC
