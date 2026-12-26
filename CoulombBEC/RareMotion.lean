module

public import CoulombBEC.ActiveVelocity
public import CoulombBEC.NearForceBudget

/-!
# The inverse moment of the transport correction gains seven powers of the cutoff radius
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

open MeasureTheory

def rareCost (d R t : ℝ) := 3 * moving R t ^2 * ballExpense d R

theorem cost_reduce (d R t : ℝ) :
    rareCost d R t = t^2 * rareCost d R 1 := by
  unfold rareCost moving motionCoeff stressUnit
  ring

theorem rare_cap (A : WaveFrame b.side ψ) (h : Ground b ψ)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (hp : p ≠ 0) (hs : ShortMode b.side R p) :
    FieldCap b R p A.val (fun ε ↦ A.transportVector (flowJet b R p ε))
      (b.N * rareCost b.density R (energy b.side p)) := by
  have hb : IntBudget (positionLaw A.val) (incidence b (ballKernel b.side R 1))
      (b.N * ballExpense b.density R) :=
    h.coulomb_ball hl hd A.base hs.pos (by linarith [hs.strict])
  have hg := A.weighted_budget (hb.scale (by positivity :
    0 ≤ 3 * moving R (energy b.side p)^2))
  refine FieldCap.uniform (hg.weaken (le_of_eq (by unfold rareCost; ring)))
    (Eventually.of_forall fun X ε hε ↦ ?_)
  rw [flowJet_eq hε]
  refine (vectorPower_mul (closeJet b R ε p hε).val A.val X).trans_le ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (vectorPower_three _ X (fun i ↦ moving R (energy b.side p)^2 *
    (incident (ballKernel b.side R 1) i X / b.density)^2) (active_value hε hp X)).trans_eq ?_
  simp only [← mul_sum,incidence,mul_assoc]

end Zoom

end CoulombBEC
