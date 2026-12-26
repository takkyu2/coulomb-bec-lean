module

public import CoulombBEC.LinkReserve
public import CoulombBEC.SpatialRows

/-!
# Choosing all move intensities and constants before the box and the density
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

structure Pricing where
  s : ℝ
  C : ℝ
  u : ℝ
  δ : ℝ
  L : ℝ
  short : 0 < s
  small : s < 1
  gain : innerGain s
  cost : 0 < C
  unit : 0 < u
  rate : 0 < δ
  rate_le : δ ≤ 1
  load : loadFactor s * (u/δ) ≤ cloudHeight 16
  move : moveFactor L*u ≤ 1/2
  fees : 4*allocationRate (2*linkBudget) L * δ * C + 2*C*(δ/u) ≤ 1*moveFactor L
  rounding : roundingCost ≤ C
  gradient : 2*bumpExpense s ≤ C
  bound : pointAverageCost 1 ≤ C
  loss : stepLoss * farMean ≤ C
  moved : stepLoss * outerVolume ≤ C

theorem allocation_pos (L : ℝ) : 0 < allocationRate (2*linkBudget) L := by
  have := moveFactor_pos L
  have := linkBudget_pos
  unfold allocationRate
  positivity

theorem pricing_exists : Nonempty Pricing := by
  obtain ⟨s,hs,hs',hg⟩ := loss_inner zero_lt_one
  let C := max (max roundingCost (2*bumpExpense s))
    (max (pointAverageCost 1) (max (stepLoss*farMean) (stepLoss*outerVolume)))
  have hc : roundingCost ≤ C := le_trans (le_max_left ..) (le_max_left ..)
  have hp := roundingCost_pos.trans_le hc
  have hb : 0 < cloudHeight 16 := cloudHeight_pos (by norm_num)
  let t := cloudHeight 16 / loadFactor s
  have ht : 0 < t := div_pos hb (loadFactor_pos hs)
  let L := Real.sqrt (2*C/t)
  have hm := moveFactor_pos L
  have ha := allocation_pos L
  let δ := min 1 (min ((1/2)/(moveFactor L*t)) (1/(4*allocationRate (2*linkBudget) L*C)))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*(moveFactor L*t) ≤ 1/2 :=
    (le_div_iff₀ (by positivity)).mp (le_trans (min_le_right ..) (min_le_left ..))
  have hf : δ*(4*allocationRate (2*linkBudget) L*C) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (le_trans (min_le_right ..) (min_le_right ..))
  refine ⟨s,C,t*δ,δ,L,hs,hs',hg,hp,mul_pos ht hd,hd,min_le_left ..,?_,?_,?_,hc,
    (le_max_right ..).trans (le_max_left ..),(le_max_left ..).trans (le_max_right ..),
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)),
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))⟩
  · rw [mul_div_cancel_right₀ _ hd.ne']
    exact le_of_eq (mul_div_cancel₀ _ (loadFactor_pos hs).ne')
  · linarith only [he]
  · rw [show δ/(t*δ) = 1/t by field_simp,moveFactor,show L^2 = 2*C/t by
      exact Real.sq_sqrt (by positivity),← mul_div_assoc,mul_one]
    linarith only [hf]

namespace Pricing

def tax (p : Pricing) := drawTax p.C linkBudget trialBudget p.L p.u
def T (p : Pricing) := 1 + p.tax

theorem tax_nn (p : Pricing) : 0 ≤ p.tax := by
  have := p.cost
  have := p.unit
  have := linkBudget_pos
  have := trialBudget_nn
  have := moveFactor_pos p.L
  have := allocation_pos p.L
  unfold tax drawTax
  positivity

theorem T_pos (p : Pricing) : 0 < p.T := add_pos_of_pos_of_nonneg zero_lt_one p.tax_nn

theorem small_u (p : Pricing) : p.u ≤ 1 := by
  have h := p.move
  rw [moveFactor,add_mul,one_mul] at h
  linarith only [h,mul_nonneg (sq_nonneg p.L) p.unit.le]

end Pricing

end CoulombBEC
