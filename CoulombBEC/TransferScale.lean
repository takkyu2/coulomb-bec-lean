module

public import CoulombBEC.BridgeAllowance

/-!
# Conditions on a single refinement, with the threshold chosen before the trajectories
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T K M R : ℝ} {j : PathGrid b τ} {t : Finset Space}
    {E : j.Exterior} {L : j.Layout} {r : j.Path} {S : Finset (Fin b.N)}

structure Scale (j : PathGrid b τ) (t : Finset Space) (T M R : ℝ) : Prop where
  clock : j.ClockOK T
  shortTime : τ ≤ tubeTime
  side : 3*T < b.side/2
  high : 1 ≤ b.density
  net : ProbeNet t
  mesh : j.Fine M
  rate : 0 ≤ R
  fine : R * (1+probeLimit b t) ≤ M

def scaleBound (b : Box) (t : Finset Space) (R : ℝ) := R * (1+probeLimit b t)

def Layout.allow (L : j.Layout) (t : Finset Space) (R : ℝ) (r : j.Path)
    (i : Fin b.N) := R * (1+j.burden t (L.origin i) r)

theorem Scale.allow_nn (h : j.Scale t T M R) (L : j.Layout) (r : j.Path) (i : Fin b.N) :
    0 ≤ L.allow t R r i := mul_nonneg h.rate
      (add_nonneg zero_le_one (j.burden_nn h.clock.pos t _ _))

theorem Scale.allow_le (h : j.Scale t T M R) (L : j.Layout) (r : j.Path) (i : Fin b.N) :
    L.allow t R r i ≤ M :=
  (mul_le_mul_of_nonneg_left (add_le_add le_rfl (j.burden_cap h.clock.pos
    h.clock.small h.clock.side t _ _)) h.rate).trans h.fine

theorem Credit.widen {g : j.Track → ℝ} {c d : ℝ} (h : j.Credit T g c) (he : c ≤ d) :
    j.Credit T g d :=
  ⟨h.nn,h.narrow,fun o p y ↦ (h.incoming o p y).trans (mul_le_mul_of_nonneg_right he
    (Finset.expect_nonneg fun a _ ↦ h.nn a))⟩

structure Localized (E : j.Exterior) (L : j.Layout) (S : Finset (Fin b.N))
    (t : Finset Space) (T K M R : ℝ) (r : j.Path) : Prop where
  scale : j.Scale t T M R
  narrow : L.mark T E.labels
  belongs : S ⊆ E.labels
  equal : j.Shares E.labels r E.path
  size : ∀ i ∈ S, j.Sized (L.radius i)
  funds : ∀ i ∈ S, bridgeAllowance (L.radius i) T K τ ≤ R
  localize : ∀ i ∈ S, j.Covers (L.terminal i) (L.origin i) (L.radius i) T
  close : ∀ i ∈ S, L.reachable i
  site : ∀ i ∈ S, j.Managed t E.labels r E.base (L.origin i) K

def Layout.due (L : j.Layout) (t : Finset Space) (T K : ℝ) (r : j.Path)
    (i : Fin b.N) := exteriorBudget (L.radius i) T (K + j.burden t (L.origin i) r)

theorem Localized.cost (h : Localized E L S t T K M R r) {i : Fin b.N} (hi : i ∈ S) :
    j.Budget (L.radius i) (L.localField E i) (L.due t T K r i) := by
  unfold Layout.localField
  rw [← h.equal.field]
  exact (h.site i hi).bill h.scale.clock.pos h.scale.clock.small h.scale.mesh
    (h.size i hi) (zero_lt_one.trans_le (L.pos i)) h.scale.side h.scale.clock.scale
    h.scale.clock.capped h.scale.clock.cap (h.localize i hi) h.scale.net i

end PathGrid

end CoulombBEC
