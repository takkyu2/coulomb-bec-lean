module

public import CoulombBEC.TubeIndicators

/-!
# The product of the two conditional replacement scores in the original ensemble
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ} {X : j.Transfer}

def score (j : PathGrid b τ) (e : ℝ) (I : Finset (Fin b.N))
    (D P : j.Layout) (W : j.Tracks → ℝ) (x : j.Tracks) :=
  j.bundle I D.radius x * insertLaw I (P.withPins e I) (D.withPins e I) x W

theorem score_nn (j : PathGrid b τ) (hτ : 0 < τ) (e : ℝ) (I : Finset (Fin b.N))
    (D P : j.Layout) {W : j.Tracks → ℝ} (hw : ∀ y, 0 ≤ W y) (x : j.Tracks) :
    0 ≤ j.score e I D P W x :=
  mul_nonneg (prod_nonneg fun _ _ ↦ flag_nn _) (insert_nn (P.withPins_nn hτ e I)
    (D.withPins_nn hτ e I) hw I x)

theorem product_insert (j : PathGrid b τ) (I J : Finset (Fin b.N))
    (D P Q W V : j.Tracks → ℝ) (x : j.Tracks) :
    pairInsert I J D P Q (fun _ y z ↦ W y * V z) x =
      insertLaw I P D x W * insertLaw J Q D x V := by
  simp only [pairInsert,insert_scale]
  simp_rw [mul_comm (W _) (insertLaw J Q D x V)]
  rw [insert_scale,mul_comm]

namespace Transfer

def squareWeight (X : j.Transfer) (e : ℝ) (W V : j.Tracks → ℝ) (x : j.Tracks) :=
  j.pinnedPath e X.proposal.initial X.proposal.terminal x *
    j.score e X.plan.first.labels X.proposal X.first W x *
    j.score e X.plan.second.labels X.proposal X.second V x

theorem Valid.product (h : X.Valid T)
    (hj : X.env.labels = X.plan.first.labels ∪ X.plan.second.labels)
    (e : ℝ) (W V : j.Tracks → ℝ) (x : j.Tracks) :
    X.squareWeight e W V x = X.pairWeight e (fun _ y z ↦ W y * V z) x := by
  have he : X.squareWeight e W V x = X.proposal.withPins e X.env.labels x *
      (insertLaw X.plan.first.labels (X.first.withPins e X.plan.first.labels)
        (X.proposal.withPins e X.plan.first.labels) x W *
       insertLaw X.plan.second.labels (X.second.withPins e X.plan.second.labels)
        (X.proposal.withPins e X.plan.second.labels) x V) := by
    rw [squareWeight,score,score,Layout.withPins,hj,bundle_union]
    ring
  rw [he,pairWeight,j.product_insert]
  by_cases hx : j.bundle X.env.labels X.proposal.radius x = 0
  · simp [Layout.withPins,hx]
  have hf {i} (hi : i ∈ X.env.labels) (hn : i ∉ X.plan.first.labels) :
      X.first.radius i = X.proposal.radius i := by
    rw [h.labels,X.plan.side₁,union_assoc] at hi
    exact (h.exch.fixed₁ i ((mem_union.mp hi).resolve_right hn)).2.2
  have hg {i} (hi : i ∈ X.env.labels) (hn : i ∉ X.plan.second.labels) :
      X.second.radius i = X.proposal.radius i := by
    rw [h.labels,X.plan.side₂,union_assoc] at hi
    exact (h.exch.fixed₂ i ((mem_union.mp hi).resolve_right hn)).2.2
  rw [Layout.refresh_law hx h.labels₁ (P:=X.first) (fun i ↦ hf (i:=i)),
    Layout.refresh_law hx h.labels₂ (P:=X.second) (fun i ↦ hg (i:=i))]

end Transfer
end PathGrid

end CoulombBEC
