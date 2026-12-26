module

public import CoulombBEC.DistantCloud

/-!
# Inverse-cube decay after two signed spatial differences
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ℓ R : ℝ} {b : Box} {x y z : Site} {U : Site → ℝ}

def mixedPrice := 1000 * cloudConstant 2
def cubeTail (r : ℝ) := 1 / (1+r)^3

theorem mixedPrice_pos : 0 < mixedPrice := mul_pos (by norm_num) (cloudConstant_pos _)

theorem cubeTail_pos {r : ℝ} (hr : 0 ≤ r) : 0 < cubeTail r := by
  unfold cubeTail; positivity

theorem CloudBand.mixed (h : CloudBand ℓ R 0 1 U) (hl : 0 < ℓ) (hr : 0 < R)
    (hx : 1 + siteRadius ℓ x ≤ 10*R) (y z : Site) :
    |spaceStep z (spaceStep y U) x| ≤ mixedPrice * cubeTail (siteRadius ℓ x) *
      siteRadius ℓ y * siteRadius ℓ z := by
  have hh := ((h.diff hl y).diff hl z).bound hl hr x
  rw [one_mul] at hh
  refine hh.trans ?_
  have hn := radius_nn hl x
  have ha : cloudConstant 2 / R ^ 3 ≤ mixedPrice * cubeTail (siteRadius ℓ x) := by
    rw [cubeTail,mixedPrice,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
      (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 3)
      (cloudConstant_pos 2).le]
  exact (mul_le_mul_of_nonneg_left ha (mul_nonneg (radius_nn hl y)
    (radius_nn hl z))).trans_eq (by ring)

theorem radius_reverse (hl : 0 < ℓ) (x y : Site) :
    siteRadius ℓ x ≤ siteRadius ℓ (x+y) + siteRadius ℓ y := by
  simpa only [add_neg_cancel_right,siteRadius_neg] using siteRadius_add hl (x+y) (-y)

theorem mixed_match (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2)
    (w : Bool) (hx : R+4 < siteRadius b.side x)
    (hy : siteRadius b.side y ≤ 1) (hz : siteRadius b.side z ≤ 1) :
    spaceStep z (spaceStep y (siteConv (rowCloud b.side w) (cloudPDF b.side R))) x =
      spaceStep z (spaceStep y (rowCloud b.side w)) x := by
  have hm := rowCloud_match hl hr hs w
  have h₁ := radius_reverse b.side_pos x y
  have h₂ := radius_reverse b.side_pos x z
  have h₃ := radius_reverse b.side_pos (x+z) y
  unfold spaceStep
  rw [hm (x+z+y) (by linarith),hm (x+z) (by linarith),hm (x+y) (by linarith),
    hm x (by linarith)]
  ring

theorem rowCloud_mixed (hl : 1 < b.side/2) (w : Bool) (x : Site)
    (hy : siteRadius b.side y ≤ 1) (hz : siteRadius b.side z ≤ 1) :
    |spaceStep z (spaceStep y (rowCloud b.side w)) x| ≤
      mixedPrice * cubeTail (siteRadius b.side x) * siteRadius b.side y * siteRadius b.side z := by
  rcases le_or_gt (siteRadius b.side x) 9 with hx|hx
  · exact (rowCloud_band hl w).mixed b.side_pos zero_lt_one (by linarith) _ _
  let R := (1+siteRadius b.side x)/4
  have hr : 0 < R := by unfold R; linarith
  have hs : R < b.side/2 := by unfold R; linarith only [radius_diameter b.side_pos x,hl]
  rw [← mixed_match hl hr hs w (by unfold R; linarith only [hx]) hy hz]
  exact (broad_band hl hr hs w).mixed b.side_pos hr (by unfold R; linarith) _ _

end CoulombBEC
