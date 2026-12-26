module

public import CoulombBEC.DilatedForce
public import CoulombBEC.FarForceBudget

/-!
# An outer force budget uniform up to a prescribed physical frequency
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

open MeasureTheory
variable {F : FieldFn b.N}

def outerCost (d R r t : ℝ) :=
  2 * (linkCharge d (R/r) t * (3 * price d R r) +
    2 * (diagCharge d (R/r) t * (9 * price d R r) +
      3*(smoothCharge d (R/r) t)^2 * (2*(shieldExpense d (R/r) + (2/(R/r)^4 / d)^2))))

theorem far_budget (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hr : 1 ≤ r) (hR : 0 < R) (hs : (R/r) < b.side/8) (t : ℝ) :
    IntBudget (positionLaw F) (farGauge b (R/r) t) (b.N * outerCost b.density R r t) := by
  have hl' := (far_force h hl hd hF hr hR).scale
    (by unfold linkCharge; positivity : 0 ≤ linkCharge b.density (R/r) t)
  have hd' := (far_diagonal h hl hd hF hr hR).scale
    (by unfold diagCharge; positivity : 0 ≤ diagCharge b.density (R/r) t)
  have hs' := (h.shield_budget hF hl hd (div_pos hR (zero_lt_one.trans_le hr)) hs).scale
    (by positivity : 0 ≤ 3*(smoothCharge b.density (R/r) t)^2)
  refine ((hl'.add ((hd'.add hs').scale zero_le_two)).scale zero_le_two).weaken ?_
  exact le_of_eq (by unfold outerCost; ring)

theorem far_cap (A : WaveFrame b.side ψ) (h : Ground b ψ)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (hp : p ≠ 0) (hr : 1 ≤ r) (hR : 0 < R) (hs : ShortMode b.side (R/r) p) :
    FieldCap b (R/r) p A.val (A.farMechanical (R/r) p (farForce b (R/r)))
      (b.N * outerCost b.density R r (energy b.side p)) := by
  refine FieldCap.uniform (A.weighted_budget
    (far_budget h hl hd A.base hr hR hs.strict (energy b.side p))) (ae_of_all _ fun X ε hε ↦ ?_)
  change vectorPower (fun a ↦ (flowJet b (R/r) p ε).mechanical (farForce b (R/r)) a * A.val) X ≤ _
  rw [flowJet_eq hε,vectorPower_mul]
  exact mul_le_mul_of_nonneg_right (hε.far_force hp X) (sq_nonneg _)

end Zoom

end CoulombBEC
