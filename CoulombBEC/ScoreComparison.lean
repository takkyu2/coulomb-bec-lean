module

public import CoulombBEC.InsertionSupport

/-!
# Conditional and unconditional bounds for products of open-path replacement scores
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Transfer

variable {b : Box} {τ e T K M R : ℝ} {j : PathGrid b τ} {t : Finset Space}
    {X : j.Transfer} {w : j.Tracks} {W V B : j.Tracks → ℝ}

structure Match (X : j.Transfer) (e : ℝ) (W V : j.Tracks → ℝ)
    (w x y z u : j.Tracks) : Prop where
  linked : X.Linked w x y z u
  base : X.proposal.withPins e X.env.labels x ≠ 0
  side₁ : X.first.withPins e X.env.labels y ≠ 0
  side₂ : X.second.withPins e X.env.labels z ≠ 0
  back : X.reverse.withPins e X.env.labels u ≠ 0
  select₁ : W y ≠ 0
  select₂ : V z ≠ 0

structure Fibre (X : j.Transfer) (t : Finset Space) (T K M R e : ℝ)
    (W V B : j.Tracks → ℝ) (w : j.Tracks) : Prop where
  ext : X.ExteriorOK w
  available : ∀ x y z, X.Active e W V w x y z → ∃ r, X.Managed t T K M R r
  pricing : ∀ x y z u, X.Match e W V w x y z u → ∃ r, X.Managed t T K M R r ∧
    exp (X.loss t T R r) * (W y * V z) ≤ B u

theorem Fibre.compare (h : X.Fibre t T K M R e W V B w)
    (hj : X.env.labels = X.plan.first.labels ∪ X.plan.second.labels)
    (hτ : 0 < τ) (hb : ∀ u, 0 ≤ B u) :
    redraw X.env.labels (X.squareWeight e W V) w ≤
      redraw X.env.labels (fun u ↦ B u * X.reverse.withPins e X.env.labels u) w := by
  by_cases ha : ∃ x y z, X.Active e W V w x y z
  · obtain ⟨x,y,z,hx⟩ := ha
    have hm := h.available x y z hx
    have hv := hm.choose_spec.valid
    rw [show X.squareWeight e W V = _ from funext (hv.product hj e W V)]
    refine conditional hm h.ext e _ B hb fun x y z u hl hx hy hz hu hn ↦ ?_
    exact h.pricing x y z u ⟨hl,hx,hy,hz,hu,left_ne_zero_of_mul hn.ne',right_ne_zero_of_mul hn.ne'⟩
  apply expect_le_expect
  intro x _
  have he : X.squareWeight e W V (patch X.env.labels w x) = 0 := by
    by_contra hx
    exact ha ⟨_,witnesses hj (w:=w) (fun _ hi ↦ patch_out hi _ _) hx⟩
  rw [he]
  exact mul_nonneg (hb _) (X.reverse.withPins_nn hτ ..)

def fibreAt (X : j.Transfer) (w : j.Tracks) : j.Transfer :=
  {X with env := {X.env with path := bringHome X.proposal.terminal w}}

theorem scores (h : ∀ w, (X.fibreAt w).Fibre t T K M R e W V B w)
    (hj : X.env.labels = X.plan.first.labels ∪ X.plan.second.labels)
    (hτ : 0 < τ) (hb : ∀ u, 0 ≤ B u) :
    (𝔼 x, X.squareWeight e W V x) ≤
      𝔼 u, B u * X.reverse.withPins e X.env.labels u := by
  rw [avg_redraw X.env.labels,avg_redraw X.env.labels
    (fun u ↦ B u * X.reverse.withPins e X.env.labels u)]
  exact expect_le_expect fun w _ ↦ (h w).compare hj hτ hb

end PathGrid.Transfer

end CoulombBEC
