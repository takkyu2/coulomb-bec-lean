module

public import CoulombBEC.KineticWindow
public import CoulombBEC.Scales

/-!
# An explicit density threshold for the approximation, independent of the box
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {P Q R d : ℝ} {b : Box} {ψ : Amp b.N}

def jacobianCost (P R : ℝ) := P^2 + 24*R*(1+P^2)^2

def diagonalCost (P R : ℝ) :=
  slopeCost + 3*cubicRate P + 24*R*(1+P^2)^2 * modeBudget P * (3*staticConstant)

def driftParameter (P : ℝ) := fieldDirichlet P * P^3

def driftScale (P : ℝ) :=
  (1 + energyConstant + diagonalCost P (driftParameter P) +
    jacobianCost P (driftParameter P) * staticRate) * P^3

theorem driftParameter_pos (hp : 0 < P) : 0 < driftParameter P :=
  mul_pos (fieldDirichlet_pos hp) (pow_pos hp _)

theorem diagonalCost_pos (hp : 0 < P) (hr : 0 < R) : 0 < diagonalCost P R := by
  have := slopeCost_pos
  have := modeBudget_pos hp
  have := staticConstant_pos
  have := potentialCut_pos hp
  have := potentialCut_pos (mul_pos two_pos hp)
  unfold diagonalCost cubicRate
  positivity

theorem jacobianCost_pos (P : ℝ) (hr : 0 < R) : 0 < jacobianCost P R := by
  unfold jacobianCost
  positivity

theorem driftScale_one (hP : 1 ≤ P) : 1 ≤ driftScale P := by
  have hp := zero_lt_one.trans_le hP
  have hr := driftParameter_pos hp
  have := energyConstant_pos
  have := diagonalCost_pos hp hr
  have := jacobianCost_pos P hr
  have := staticRate_pos
  unfold driftScale
  apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hP)
  linarith only [energyConstant_pos,diagonalCost_pos hp hr,
    mul_pos (jacobianCost_pos P hr) staticRate_pos]

theorem screening_algebra (P R d A η : ℝ) :
    screeningError P R d A η = shellConstant/P^3 + 3*fieldDirichlet P/(2*R) +
      (η + diagonalCost P R/d + jacobianCost P R*A) := by
  unfold screeningError empiricalError diffLoad diagonalCost jacobianCost
  ring

theorem drift_budget (hp : 0 < P) :
    (energyConstant/driftScale P + diagonalCost P (driftParameter P)/driftScale P +
      jacobianCost P (driftParameter P)*(staticRate/driftScale P)) ≤ 1/P^3 := by
  have hr := driftParameter_pos hp
  have := energyConstant_pos
  have := diagonalCost_pos hp hr
  have := jacobianCost_pos P hr
  have := staticRate_pos
  rw [← mul_div_assoc,← add_div,← add_div,div_le_div_iff₀ _ (pow_pos hp 3),one_mul]
  · unfold driftScale
    linarith only [pow_pos hp 3]
  · unfold driftScale; positivity

theorem Ground.gradient_rate (h : Ground b ψ) (hl : 1 ≤ b.side) (hP : 1 ≤ P)
    (hd : driftScale P ^ 4 ≤ b.density) :
    gradientCost b (activeModes b P) (screening b.side) ψ / b.volume ≤
      (shellConstant + 5/2) / P^3 := by
  have hq := driftScale_one hP
  have hq' := zero_lt_one.trans_le hq
  have hp := zero_lt_one.trans_le hP
  have hr := driftParameter_pos hp
  have hs := scale_hd hq hd
  have he := (energy_rate hq hd).trans
    (div_le_div_of_nonneg_left energyConstant_pos.le hq' (le_self_pow₀ hq (by decide)))
  have hv := div_le_div_of_nonneg_left (diagonalCost_pos hp hr).le hq'
    ((le_self_pow₀ hq (by decide : 4 ≠ 0)).trans hd)
  have ha := (uniform_static h hl hs (cutIndex (driftScale P)) (one_div_pos.mpr hq')
    (one_div_le_one_div_of_le one_pos hq |>.trans_eq (by norm_num))).trans (static_rate hq hd)
  have hh := (add_le_add (add_le_add he hv)
    (mul_le_mul_of_nonneg_left ha (jacobianCost_pos P hr).le)).trans (drift_budget hp)
  refine (h.gradient_estimate hl hs hp hr (cutIndex (driftScale P))).trans ?_
  rw [screening_algebra]
  refine (add_le_add le_rfl hh).trans_eq ?_
  unfold driftParameter
  have := fieldDirichlet_pos hp
  field_simp
  ring

end CoulombBEC
