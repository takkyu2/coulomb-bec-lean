module

public import CoulombBEC.Cancellation

/-!
# Local bridge parameters and a common exterior for several endpoint arrangements
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ}

structure Exterior (j : PathGrid b τ) where
  labels : Finset (Fin b.N)
  path : j.Path
  base : j.Point
  anchor : Fin b.N → Site

structure Layout (j : PathGrid b τ) where
  initial : j.Point
  terminal : j.Point
  radius : Fin b.N → ℝ
  pos : ∀ i, 1 ≤ radius i
  origin : Fin b.N → Site

namespace Layout

variable (L : j.Layout) (E : j.Exterior)

def law (i : Fin b.N) :=
  j.carried E.labels i (L.radius i) E.path E.base (L.initial i) (L.terminal i) (E.anchor i)

def onGroup (x : j.Tracks) := j.groupWeight E.labels L.terminal E.base (L.law E) x

def data (C : Fin b.N → ℝ) : j.BridgeData := ⟨L.terminal,L.law E,C⟩

def localField (i : Fin b.N) :=
  j.passengerField E.labels i E.path E.base (L.terminal i) (L.origin i)

def shift (i : Fin b.N) :=
  j.displacement E.labels E.path E.base (E.anchor i) (L.origin i)

def mark (T : ℝ) (I : Finset (Fin b.N)) : Prop :=
  ∀ i ∈ I, L.radius i/8 ≤ T

def reachable (i : Fin b.N) :=
  j.within (L.radius i/128) (L.terminal i) (L.initial i)

def coincides (P : j.Layout) (i : Fin b.N) :=
  L.initial i = P.initial i ∧ L.terminal i = P.terminal i ∧ L.radius i = P.radius i

theorem law_nn (hτ : 0 < τ) (i : Fin b.N) (x : j.Track) : 0 ≤ L.law E i x :=
  j.tubeLaw_nn hτ _ _ _ _

theorem confine (hτ : 0 < τ) {I : Finset (Fin b.N)} (h : L.mark T I) :
    j.Confined T I (L.law E) := by
  refine fun i hi x ↦ ⟨L.law_nn E hτ i x,fun hx ↦ ?_⟩
  have hh : j.activeTrack (L.radius i) x := by
    by_contra hn
    exact hx (by simp [law,carried,tubeLaw,tubeBase,hn])
  exact hh.trapped (zero_lt_one.trans_le (L.pos i)) (h i hi)

theorem shared {P : j.Layout} {i : Fin b.N} (h : L.coincides P i) :
    L.law E i = P.law E i := by
  rw [law,law,h.1,h.2.1,h.2.2]

theorem matching {P : j.Layout} {I : Finset (Fin b.N)} (h : ∀ i ∈ I, L.coincides P i)
    (C C' : Fin b.N → ℝ) : (L.data E C).same (P.data E C') I :=
  ⟨fun i hi ↦ (h i hi).2.1,fun i hi ↦ L.shared E (h i hi)⟩

def withPins (e : ℝ) (I : Finset (Fin b.N)) (x : j.Tracks) :=
  j.pinnedPath e L.initial L.terminal x * j.bundle I L.radius x

def factor (e : ℝ) (x : j.Tracks) :=
  j.fixedFactor e E.labels E.path E.base E.anchor L.initial L.terminal x

theorem split {x : j.Tracks} (h : j.Shares E.labels (bringHome L.terminal x) E.path) (e : ℝ) :
    L.withPins e E.labels x = L.factor E e x * L.onGroup E x := by
  have he := h.factors e L.radius E.base E.anchor L.initial
  rw [mul_assoc] at he
  exact he

end Layout
end PathGrid

end CoulombBEC
