module

public import CoulombBEC.SingleInsertion

/-!
# Extracting the witnesses needed for feasibility only when a score contributes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ e : ℝ} {j : PathGrid b τ} {I : Finset (Fin b.N)}
    {D P : j.Layout} {W : j.Tracks → ℝ} {x : j.Tracks}

theorem score_support (h : j.score e I D P W x ≠ 0) :
    j.bundle I D.radius x ≠ 0 ∧ ∃ y, P.withPins e I y ≠ 0 ∧ W y ≠ 0 ∧
      ∀ i ∉ I, y i = x i := by
  refine ⟨left_ne_zero_of_mul h,?_⟩
  by_contra! he
  have hz (y : j.Tracks) : W (patch I x y) * P.withPins e I (patch I x y) = 0 := by
    by_contra hh
    obtain ⟨i,hi,hn⟩ := he _ (right_ne_zero_of_mul hh) (left_ne_zero_of_mul hh)
    exact hn (patch_out hi _ _)
  exact h (by simp only [score,insertLaw,redraw,hz]; simp)

namespace Transfer

variable {X : j.Transfer} {w : j.Tracks} {V : j.Tracks → ℝ}

structure Active (X : j.Transfer) (e : ℝ) (W V : j.Tracks → ℝ) (w x y z : j.Tracks) : Prop where
  home : X.unchanged w x
  base : X.proposal.withPins e X.env.labels x ≠ 0
  side₁ : X.first.withPins e X.plan.first.labels y ≠ 0
  side₂ : X.second.withPins e X.plan.second.labels z ≠ 0
  outside₁ : ∀ i ∉ X.plan.first.labels, y i = x i
  outside₂ : ∀ i ∉ X.plan.second.labels, z i = x i
  select₁ : W y ≠ 0
  select₂ : V z ≠ 0

theorem witnesses (hj : X.env.labels = X.plan.first.labels ∪ X.plan.second.labels)
    (hw : X.unchanged w x) (he : X.squareWeight e W V x ≠ 0) :
    ∃ y z, X.Active e W V w x y z := by
  have hx := left_ne_zero_of_mul he
  obtain ⟨h₁,y,hy,hW,ha⟩ := score_support (right_ne_zero_of_mul hx)
  obtain ⟨h₂,z,hz,hV,hb⟩ := score_support (right_ne_zero_of_mul he)
  refine ⟨y,z,hw,?_,hy,hz,ha,hb,hW,hV⟩
  rw [Layout.withPins,hj,bundle_union]
  exact mul_ne_zero (left_ne_zero_of_mul hx) (mul_ne_zero h₁ h₂)

end Transfer
end PathGrid

end CoulombBEC
