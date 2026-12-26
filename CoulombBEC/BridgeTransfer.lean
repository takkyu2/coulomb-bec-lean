module

public import CoulombBEC.EndpointExchange

/-!
# Combining endpoint bookkeeping with the four-sample analytic estimate
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T K M R : ℝ} {j : PathGrid b τ} {t : Finset Space}
    {r : j.Path}

structure Transfer (j : PathGrid b τ) where
  env : j.Exterior
  plan : SelectionPair (Fin b.N)
  proposal : j.Layout
  first : j.Layout
  second : j.Layout
  reverse : j.Layout
  overlaps : Finset (Fin b.N)

namespace Transfer

variable (X : j.Transfer)

structure Valid (X : j.Transfer) (T : ℝ) : Prop where
  labels : X.env.labels = X.plan.all
  cuts : Cuts X.plan
  exch : Exchange X.plan X.overlaps X.proposal X.first X.second X.reverse
  sep : Separated X.plan X.proposal X.first X.second X.reverse T

structure Managed (X : j.Transfer) (t : Finset Space) (T K M R : ℝ) (r : j.Path) : Prop where
  valid : X.Valid T
  start : Localized X.env X.proposal X.plan.alone t T K M R r
  side₁ : Localized X.env X.first X.plan.alone t T K M R r
  side₂ : Localized X.env X.second X.plan.alone t T K M R r
  finish : Localized X.env X.reverse X.plan.alone t T K M R r

def adjust (t : Finset Space) (R : ℝ) (r : j.Path) (L : j.Layout) :=
  L.data X.env (L.allow t R r)

def collisionPrice (t : Finset Space) (R : ℝ) (r : j.Path) :=
  ∑ i ∈ X.overlaps, ((X.first.allow t R r i + X.second.allow t R r i) +
    (X.proposal.allow t R r i + X.reverse.allow t R r i))

def loss (t : Finset Space) (T R : ℝ) (r : j.Path) :=
  (X.adjust t R r X.proposal).priceSquare (X.adjust t R r X.first)
    (X.adjust t R r X.second) (X.adjust t R r X.reverse) T X.env.base X.plan
    (X.collisionPrice t R r)

variable {X}

theorem Managed.four (h : X.Managed t T K M R r) :
    Four T X.plan (X.adjust t R r X.proposal) (X.adjust t R r X.first)
      (X.adjust t R r X.second) (X.adjust t R r X.reverse) := by
  have g := h.valid.cuts
  have f := h.valid.exch
  have e := h.valid.labels
  have h₁ : X.plan.first.alone ⊆ X.plan.alone := by rw [g.singles]; exact subset_union_left
  have h₂ : X.plan.second.alone ⊆ X.plan.alone := by rw [g.singles]; exact subset_union_right
  exact ⟨h.start.group g.left (e.trans X.plan.side₁) h₁ h.valid.sep.d₁,
    h.start.group g.right (e.trans X.plan.side₂) h₂ h.valid.sep.d₂,
    h.start.group g.full (e.trans X.plan.whole) (subset_refl _) h.valid.sep.d,
    h.side₁.group g.left (e.trans X.plan.side₁) h₁ h.valid.sep.p₁,
    h.side₂.group g.right (e.trans X.plan.side₂) h₂ h.valid.sep.p₂,
    h.finish.group g.full (e.trans X.plan.whole) (subset_refl _) h.valid.sep.z,
    X.first.matching X.env f.fixed₁ _ _,X.second.matching X.env f.fixed₂ _ _,
    X.first.matching X.env f.kept₁ _ _,X.second.matching X.env f.kept₂ _ _⟩

theorem Managed.cost (h : X.Managed t T K M R r) :
    (X.adjust t R r X.proposal).matchedMass (X.adjust t R r X.first)
      (X.adjust t R r X.second) (X.adjust t R r X.reverse) X.plan (X.collisionPrice t R r) := by
  have g := h.valid.cuts
  have f := h.valid.exch
  exact h.four.cancellation g.singles
    (fun i hi hn ↦ Layout.same_tag (f.fixed₁ i (g.outside₁ i hi hn)) X.env _ _)
    (fun i hi hn ↦ Layout.same_tag (f.fixed₂ i (g.outside₂ i hi hn)) X.env _ _)
    f.inside (fun i ↦ f.tags X.env _ _ _ _ (i:=i)) (h.start.rated f.inside) (h.side₁.rated f.inside)
    (h.side₂.rated f.inside) (h.finish.rated f.inside) (f.shift X.env)

theorem Managed.square (h : X.Managed t T K M R r) :
    SquareBound X.plan.first.labels X.plan.second.labels X.plan.first.kept X.plan.second.kept
      (X.proposal.onGroup X.env) (X.first.onGroup X.env) (X.second.onGroup X.env)
      (X.reverse.onGroup X.env) (X.loss t T R r) := by
  have he (L : j.Layout) :
      L.onGroup X.env = (X.adjust t R r L).lawOn X.plan.all X.env.base := by
    unfold Layout.onGroup
    rw [h.valid.labels]
    rfl
  rw [he,he,he,he]
  exact h.four.square h.cost X.env.base

end Transfer
end PathGrid

end CoulombBEC
