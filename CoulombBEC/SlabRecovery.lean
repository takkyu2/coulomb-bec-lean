module

public import CoulombBEC.ComparisonNormalized
public import CoulombBEC.PaidGrid

/-!
# From the two-trajectory comparison to the single-particle infrared difference
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

namespace Slabs

open Turn Sway

variable {g : Gate} {K : ℝ} {n m k : ℕ} [NeZero n] {P : Frame n m k}
    (A : j.Slabs g K P)

variable [NeZero m] {R : j.Point → Prop} {M W U e L ε : ℝ} {S : j.Vertex → Prop}

theorem recover (h : j.Screened E g K P) (hp : j.Paid E U M)
    (p : Panel R A.input A.output (j.arrival E) M L e)
    (hc : Cover R A.input S U M) (hw : (𝔼 x, roof S U x) ≤ M)
    (hD : 128*M*(U/b.N) ≤ e) (hε : 0 < ε)
    (hT : Turn.payment M ε e (fee M*τ / b.density) L) (hC : A.Bounded R W)
    (hW : 4*(Transit.cost g K τ / b.density * Frame.damped k +
      4*W^2*refuse g b.density) ≤ e) :
    Turn.gap A.input A.output (j.arrival E) ≤ (8 * recoverCost M + 2)*e := by
  have hv := h.toUsable.valid
  have ht := h.toUsable.time
  have hb := hp.bill p
  have ha := hp.deposit hv ht h.arrival p hc hw
  have hi := hp.payments A.input p.clamp.start
    (fun x ↦ (hc.below _).trans (roof_le S hc.positive _))
    ((expect_le_expect fun x _ ↦ hc.below x).trans hw) R
  have hx := (A.normalized h hv ht hp.budget.1 hC p.clamp.stable p.clamp.disjoint).trans hW
  exact p.recover hv.bosonic (fun Y ↦ (arrival_positive hv ht Y).le)
    h.arrival hb hp.budget.1 hi ha (div_nonneg hc.positive (by positivity)) hD hε hT hx

end Slabs

end PathGrid

end CoulombBEC
