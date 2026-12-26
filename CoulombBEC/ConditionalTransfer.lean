module

public import CoulombBEC.ConditionalPins

/-!
# Comparison on each exterior fibre with the original pinned Coulomb weights
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Transfer

variable {b : Box} {τ T K M R : ℝ} {j : PathGrid b τ} {t : Finset Space}
    {X : j.Transfer} {w : j.Tracks}

def unchanged (X : j.Transfer) (w x : j.Tracks) :=
  ∀ i ∉ X.env.labels, x i = w i

structure Linked (X : j.Transfer) (w x y z u : j.Tracks) : Prop where
  base : X.unchanged w x
  first : X.unchanged w y
  second : X.unchanged w z
  reverse : X.unchanged w u
  kept₁ : ∀ i ∈ X.plan.first.kept, u i = y i
  kept₂ : ∀ i ∈ X.plan.second.kept, u i = z i

theorem Valid.link {x y z u : j.Tracks} (h : X.Valid T)
    (he : ∀ i ∈ X.plan.first.kept ∪ X.plan.second.kept,
      u i = patch X.plan.first.kept z y i) :
    X.Linked w (patch X.env.labels w x) (patch X.env.labels w y)
      (patch X.env.labels w z) (patch X.env.labels w u) := by
  have ha (v : j.Tracks) : X.unchanged w (patch X.env.labels w v) := fun _ hi ↦ patch_out hi _ _
  refine ⟨ha x,ha y,ha z,ha u,fun i hi ↦ ?_,fun i hi ↦ ?_⟩
  · have ht := h.labels₁ (mem_union_left X.plan.first.alone hi)
    rw [patch_in ht,patch_in ht,he i (mem_union_left _ hi),patch_in hi]
  have ht := h.labels₂ (mem_union_left X.plan.second.alone hi)
  rw [patch_in ht,patch_in ht,he i (mem_union_right _ hi),
    patch_out (Finset.disjoint_right.mp h.cuts.full.separate hi)]

def pairWeight (X : j.Transfer) (e : ℝ) (W : j.Tracks → j.Tracks → j.Tracks → ℝ)
    (x : j.Tracks) := X.proposal.withPins e X.env.labels x *
  pairInsert X.plan.first.labels X.plan.second.labels
    (X.proposal.withPins e X.env.labels) (X.first.withPins e X.env.labels)
    (X.second.withPins e X.env.labels) W x

theorem conditional (h : ∃ r, X.Managed t T K M R r) (he : X.ExteriorOK w) (e : ℝ)
    (W : j.Tracks → j.Tracks → j.Tracks → ℝ) (B : j.Tracks → ℝ)
    (hb : ∀ u, 0 ≤ B u)
    (hw : ∀ x y z u, X.Linked w x y z u → X.proposal.withPins e X.env.labels x ≠ 0 →
      X.first.withPins e X.env.labels y ≠ 0 → X.second.withPins e X.env.labels z ≠ 0 →
      X.reverse.withPins e X.env.labels u ≠ 0 → 0 < W x y z →
      ∃ r, X.Managed t T K M R r ∧ exp (X.loss t T R r) * W x y z ≤ B u) :
    redraw X.env.labels (X.pairWeight e W) w ≤
      redraw X.env.labels (fun u ↦ B u * X.reverse.withPins e X.env.labels u) w := by
  have hv := h.choose_spec.valid
  have hd := Layout.conditional he.home (X.proposal.outside_self X.env.labels) e
  have hp := Layout.conditional he.home he.left e
  have hq := Layout.conditional he.home he.right e
  have hz := Layout.conditional he.home he.final e
  have hc := X.proposal.factor_nn X.env h.choose_spec.start.scale.clock.pos e w
  rcases hc.eq_or_lt with hc|hc
  · simp [redraw,pairWeight,hd,hz,← hc]
  refine patch_transfer hv.labels₁ hv.labels₂ hc.le hd hp hq hz W B ?_
  refine adaptive h _ _ (fun _ ↦ hb _) fun x y z u hx hy hz' hu ha hw' ↦ ?_
  exact hw _ _ _ _ (hv.link ha) (by rw [hd]; exact mul_ne_zero hc.ne' hx)
    (by rw [hp]; exact mul_ne_zero hc.ne' hy) (by rw [hq]; exact mul_ne_zero hc.ne' hz')
    (by rw [hz]; exact mul_ne_zero hc.ne' hu) hw'

end PathGrid.Transfer

end CoulombBEC
