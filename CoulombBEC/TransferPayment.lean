module

public import CoulombBEC.TransferScale

/-!
# Local hypotheses on the reverse trajectories supply the entire analytic price
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T K M R : ℝ} {j : PathGrid b τ} {t : Finset Space}
    {E : j.Exterior} {L : j.Layout} {r : j.Path} {S A I J : Finset (Fin b.N)}

namespace Localized

variable (h : Localized E L S t T K M R r)
include h

theorem charges {i : Fin b.N} (hi : i ∈ S) :
    tiltPrice (L.radius i) τ (L.due t T K r i) ≤ M ∧
    opponentCost (L.radius i) τ (tiltPrice (L.radius i) τ (L.due t T K r i)) ≤
      L.allow t R r i ∧
    logPrice (L.radius i) τ (L.due t T K r i) + selfPrice ≤ L.allow t R r i := by
  have hx := j.burden_nn h.scale.clock.pos t (L.origin i) r
  have ha := bridgeAllowance_bound (L.radius i) T K τ hx
  have he := mul_le_mul_of_nonneg_right (h.funds i hi) (add_nonneg zero_le_one hx)
  exact ⟨ha.1.trans (he.trans (h.scale.allow_le L r i)),ha.2.1.trans he,ha.2.2.trans he⟩

theorem credit {i : Fin b.N} (hi : i ∈ S) :
    j.Credit T (L.law E i) (L.allow t R r i) := by
  have hc := h.scale.clock
  exact (h.scale.mesh.carried_credit hc.side hc.pos hc.small h.scale.shortTime (L.pos i)
    (h.narrow i (h.belongs hi)) (h.close i hi) (h.cost hi) (h.charges hi).1
      (E.anchor i)).widen (h.charges hi).2.1

theorem rated (ha : A ⊆ S) :
    Rated (L.data E (L.allow t R r)) A (L.shift E) (L.allow t R r) := by
  have hc := h.scale.clock
  refine ⟨fun i hi ↦ ?_⟩
  have hx := ha hi
  exact (h.scale.mesh.local_mass hc.side h.scale.high hc.pos hc.small h.scale.shortTime
    (L.pos i) (h.belongs hx) (h.close i hx) (h.cost hx) (E.anchor i)).le
      (h.charges hx).2.2

theorem group (hG : Groups I J A) (he : E.labels = I ∪ J ∪ A) (ha : A ⊆ S)
    (hh : ∀ i ∈ I, ∀ k ∈ J, j.touch T (L.terminal i) (L.terminal k) = 0) :
    j.Chamber T I J A L.terminal (L.law E) (L.allow t R r) := by
  refine ⟨h.scale.clock,hG,h.scale.allow_nn L r,?_,fun _ hi ↦ h.credit (ha hi),hh⟩
  rw [← he]
  exact L.confine E h.scale.clock.pos h.narrow

end Localized
end PathGrid

end CoulombBEC
