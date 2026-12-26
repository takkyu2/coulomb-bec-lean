module

public import CoulombBEC.ShapeCost
public import CoulombBEC.CoulombCut

/-!
# A global smooth replacement of squared distance, exact in the short physical ball
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ r s : ℝ} {i j : Fin N}

def sep (ℓ : ℝ) (i j : Fin N) (X : Torus N) := siteRadius ℓ (relativeSite i j X)

theorem sep_nn (hl : 0 < ℓ) (i j : Fin N) (X : Torus N) : 0 ≤ sep ℓ i j X :=
  radius_nn hl _

theorem sep_swap (ℓ : ℝ) (i j : Fin N) (X : Torus N) : sep ℓ j i X = sep ℓ i j X := by
  rw [sep,sep,relativeSite,relativeSite,← neg_sub,siteRadius_neg]

theorem sep_triangle (hl : 0 < ℓ) (i j k : Fin N) (X : Torus N) :
    sep ℓ i j X ≤ sep ℓ i k X + sep ℓ j k X :=
  siteRadius_sub hl _ _ _

theorem sep_le (hl : 0 < ℓ) (i j : Fin N) (X : Torus N) : sep ℓ i j X ≤ ℓ := by
  let z := relativeSite i j X
  have hx (c : Three) : |siteLift ℓ z c| ≤ ℓ/2 := by
    have hp := (AddCircle.equivIoc 1 (-1/2) (z c)).property
    rw [Set.mem_Ioc] at hp
    change |ℓ * (AddCircle.equivIoc 1 (-1/2) (z c)).val| ≤ ℓ/2
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hp.1.le hl.le,
      mul_le_mul_of_nonneg_left hp.2 hl.le]
  rw [sep,← lift_norm hl]
  apply le_of_sq_le_sq _ hl.le
  rw [← coord_sum_sq]
  refine (sum_le_sum (s := univ) fun c _ ↦ (sq_le_sq.mpr ((hx c).trans (le_abs_self _)))).trans ?_
  simp
  nlinarith [sq_nonneg ℓ]

def flatShape (x : Space) := unitCore (‖x‖^2) * (‖x‖^2-1)
def flatAt (ℓ s : ℝ) (i j : Fin N) : Torus N → ℝ :=
  (s^2) • ((fun _ ↦ (1:ℝ)) + scaledShape ℓ s i j flatShape)
def flatSq (ℓ : ℝ) (i j : Fin N) := flatAt ℓ (ℓ/4) i j

theorem bump_one_sq (hr : |r| ≤ 1/2) : unitCore (r^2) = 1 := by
  apply unitCore.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change r^2 ≤ 1/2
  nlinarith [sq_abs r,abs_nonneg r]

theorem bump_zero_sq (hr : 1 ≤ r) : unitCore (r^2) = 0 := by
  apply unitCore.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact one_le_pow₀ hr

theorem flat_local : LocalShape flatShape := by
  have hc : ContDiff ℝ ∞ (fun x : Space ↦ ‖x‖^2) := by
    simp only [← coord_sum_sq]
    fun_prop
  refine ⟨(unitCore.contDiff.comp hc).mul (hc.sub contDiff_const),fun x hx ↦ ?_⟩
  rw [flatShape,bump_zero_sq hx.le,zero_mul]

theorem flat_smooth (hl : 0 < ℓ) (hs : 0 < s) (hr : s < ℓ/2) (i j : Fin N) :
    BoxSmooth ℓ (flatAt ℓ s i j) :=
  ((BoxSmooth.const ℓ 1).add (flat_local.scaled hl hs hr i j)).scale _

theorem flatSq_smooth (hl : 0 < ℓ) (i j : Fin N) : BoxSmooth ℓ (flatSq ℓ i j) :=
  flat_smooth hl (by positivity : 0 < ℓ/4) (by linarith) i j

theorem flat_formula (hl : 0 < ℓ) (hs : 0 < s) (i j : Fin N) (X : Torus N) :
    flatAt ℓ s i j X =
      s^2 * (1 + unitCore ((sep ℓ i j X/s)^2) * ((sep ℓ i j X/s)^2-1)) := by
  simp only [flatAt,Pi.smul_apply,smul_eq_mul,Pi.add_apply,scaledShape,flatShape,scaled_norm hl hs,sep]

theorem flat_inside (hl : 0 < ℓ) (hs : 0 < s) {X : Torus N}
    (hx : sep ℓ i j X ≤ s/2) : flatAt ℓ s i j X = sep ℓ i j X ^ 2 := by
  have hn := sep_nn hl i j X
  rw [flat_formula hl hs,bump_one_sq (by
    rw [abs_of_nonneg (by positivity : 0 ≤ sep ℓ i j X / s),div_le_iff₀ hs]
    linarith)]
  field_simp
  ring

theorem flat_near (hl : 0 < ℓ) (hs : 0 < s) {X : Torus N}
    (hx : sep ℓ i j X < s/2) :
    flatAt ℓ s i j =ᶠ[𝓝 X] (fun Y ↦ sep ℓ i j Y ^ 2) := by
  have hc : Continuous (sep ℓ i j) := pair_radius_cont _ _ _
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with Y hy
  exact flat_inside hl hs (le_of_lt hy)

theorem flat_compare (hl : 0 < ℓ) (i j : Fin N) (X : Torus N) :
    sep ℓ i j X^2 / 16 ≤ flatSq ℓ i j X ∧ flatSq ℓ i j X ≤ 4 * sep ℓ i j X^2 := by
  let s := ℓ/4
  have hs : 0 < s := by unfold s; positivity
  let r := sep ℓ i j X
  have hr : 0 ≤ r := sep_nn hl _ _ _
  have hr' : r ≤ 4*s := by unfold r s; linarith [sep_le hl i j X]
  change r^2 / 16 ≤ flatAt ℓ s i j X ∧ flatAt ℓ s i j X ≤ 4*r^2
  by_cases hh : r ≤ s/2
  · rw [flat_inside hl hs hh]
    change r^2/16 ≤ r^2 ∧ r^2 ≤ 4*r^2
    constructor <;> nlinarith [sq_nonneg r]
  rw [flat_formula hl hs]
  let w := unitCore ((r/s)^2)
  have he : s^2 * (1+w*((r/s)^2-1)) = (1-w)*s^2+w*r^2 := by field_simp;ring
  rw [he]
  have hw : 0 ≤ w := unitCore.nonneg
  have hw' : w ≤ 1 := unitCore.le_one
  have hw0 := sub_nonneg.mpr hw'
  have h₁ : r^2/16 ≤ s^2 := by nlinarith [pow_le_pow_left₀ hr hr' 2]
  have h₂ : s^2 ≤ 4*r^2 := by nlinarith [pow_le_pow_left₀ hs.le (show s ≤ 2*r by linarith) 2]
  constructor
  · linear_combination (1-w) * h₁ + (15/16)*w*sq_nonneg r
  linear_combination (1-w) * h₂ + 3*w*sq_nonneg r

end CoulombBEC
