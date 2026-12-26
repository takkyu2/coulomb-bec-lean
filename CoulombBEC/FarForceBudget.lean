module

public import CoulombBEC.ShieldSum

/-!
# Uniform domination of the long range force after combining the three contributions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {ψ : Amp b.N} {F : FieldFn b.N} {u : Wave → ℝ}

theorem vectorPower_sub {N : ℕ} (U V : VectorWave N) (X : Torus N) :
    vectorPower (U-V) X ≤ 2*(vectorPower U X + vectorPower V X) := by
  simpa only [sub_eq_add_neg,vectorPower,Pi.neg_apply,norm_neg] using vectorPower_add U (-V) X

def farGauge (b : Box) (R t : ℝ) (X : Torus b.N) :=
  2 * (linkCharge b.density R t * vectorPower (farForce b R) X +
    2 * (diagCharge b.density R t * diagonalPower b R X +
      3*(smoothCharge b.density R t)^2 * (2*(incidence b (shield b.side R) X +
        b.N * (2/R^4 / b.density)^2))))

def farExpense (d R t : ℝ) :=
  2 * (linkCharge d R t * (3 * samplePrice d R) +
    2 * (diagCharge d R t * (9 * samplePrice d R) +
      3*(smoothCharge d R t)^2 * (2*(shieldExpense d R + (2/R^4 / d)^2))))

theorem SmallBand.far_force (h : SmallBand b.side R ε p) (hp : p ≠ 0) (X : Torus b.N) :
    vectorPower ((closeJet b R ε p h).mechanical (farForce b R)) X ≤
      farGauge b R (energy b.side p) X := by
  let v := closeJet b R ε p h
  let F := farForce b R
  have he := vectorPower_rows (U:=v.smoothAction R) (X:=X)
    (u:=shieldSpeed b R X) (h.smooth_entry hp X)
  have hb := he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (shield_power h.pos h.strict X) (sq_nonneg _)) (by norm_num))
  rw [← mul_assoc] at hb
  change vectorPower (v.linking F + v.curvature (farForce b R)) X ≤ _
  rw [v.curvature_decomp h.pos]
  refine (vectorPower_add _ _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.linking_bound hp X F) ?_) zero_le_two)
  exact (vectorPower_sub _ _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.diagonal_bound hp X) hb) zero_le_two)

theorem Ground.far_budget (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hr : 0 < R) (hs : R < b.side/8) (t : ℝ) :
    IntBudget (positionLaw F) (farGauge b R t) (b.N * farExpense b.density R t) := by
  have hl' := (h.far_force hl hd hF hr).scale
    (by unfold linkCharge; positivity : 0 ≤ linkCharge b.density R t)
  have hd' := (h.far_diagonal hl hd hF hr).scale
    (by unfold diagCharge; positivity : 0 ≤ diagCharge b.density R t)
  have hs' := (h.shield_budget hF hl hd hr hs).scale
    (by positivity : 0 ≤ 3*(smoothCharge b.density R t)^2)
  refine ((hl'.add ((hd'.add hs').scale zero_le_two)).scale zero_le_two).weaken ?_
  exact le_of_eq (by unfold farExpense; ring)

theorem WaveFrame.far_cap (A : WaveFrame b.side ψ) (h : Ground b ψ)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (hp : p ≠ 0) (hs : ShortMode b.side R p) :
    FieldCap b R p A.val (A.farMechanical R p (farForce b R))
      (b.N * farExpense b.density R (energy b.side p)) := by
  refine FieldCap.uniform (A.weighted_budget
    (h.far_budget hl hd A.base hs.pos hs.strict (energy b.side p))) (ae_of_all _ fun X ε hε ↦ ?_)
  change vectorPower (fun a ↦ (flowJet b R p ε).mechanical (farForce b R) a * A.val) X ≤ _
  rw [flowJet_eq hε,vectorPower_mul]
  exact mul_le_mul_of_nonneg_right (hε.far_force hp X) (sq_nonneg _)

end CoulombBEC
