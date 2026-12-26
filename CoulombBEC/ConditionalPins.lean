module

public import CoulombBEC.LeastCharge
public import CoulombBEC.CommonFactor

/-!
# Factorisation of each pinned density on the same exterior configuration
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {E : j.Exterior} {L D : j.Layout}
    {w : j.Tracks}

def Layout.outside (L D : j.Layout) (I : Finset (Fin b.N)) :=
  j.Frozen I L.terminal D.terminal ∧ j.Frozen I L.initial D.initial

theorem Layout.outside_self (D : j.Layout) (I : Finset (Fin b.N)) : D.outside D I :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem Layout.factor_nn (D : j.Layout) (E : j.Exterior) (hτ : 0 < τ) (e : ℝ) (w : j.Tracks) :
    0 ≤ D.factor E e w :=
  mul_nonneg (prod_nonneg fun _ _ ↦ pinnedWeight_nn b.side_pos (j.step_pos hτ) _ _)
    (exp_pos _).le

theorem Layout.withPins_nn (L : j.Layout) (hτ : 0 < τ) (e : ℝ)
    (I : Finset (Fin b.N)) (w : j.Tracks) : 0 ≤ L.withPins e I w :=
  mul_nonneg (mul_nonneg
    (prod_nonneg fun _ _ ↦ pinnedWeight_nn b.side_pos (j.step_pos hτ) _ _) (exp_pos _).le)
      (prod_nonneg fun _ _ ↦ flag_nn _)

theorem Layout.conditional (he : E.path = bringHome D.terminal w)
    (ho : L.outside D E.labels) (e : ℝ) (x : j.Tracks) :
    L.withPins e E.labels (patch E.labels w x) =
      D.factor E e w * L.onGroup E x := by
  have hh (i) (hi : i ∉ E.labels) := patch_out hi w x
  have ha : j.Shares E.labels (bringHome L.terminal (patch E.labels w x)) E.path := by
    rw [he]
    exact shares_home ho.1 hh
  rw [L.split E ha,Layout.factor,fixedFactor_equal ho.1 ho.2 hh,Layout.onGroup,
    (j.group_uses _ _ _ _).read]
  rfl

theorem Layout.conditional_nn (L : j.Layout) (E : j.Exterior) (hτ : 0 < τ) (x : j.Tracks) :
    0 ≤ L.onGroup E x :=
  mul_nonneg (prod_nonneg fun _ _ ↦ L.law_nn E hτ _ _) (exp_pos _).le

structure Transfer.ExteriorOK (X : j.Transfer) (w : j.Tracks) : Prop where
  home : X.env.path = bringHome X.proposal.terminal w
  left : X.first.outside X.proposal X.env.labels
  right : X.second.outside X.proposal X.env.labels
  final : X.reverse.outside X.proposal X.env.labels

theorem Transfer.Valid.labels₁ {X : j.Transfer} {T : ℝ}
    (h : X.Valid T) : X.plan.first.labels ⊆ X.env.labels := by
  rw [h.labels,X.plan.side₁,Arm.labels,union_assoc]
  exact subset_union_right

theorem Transfer.Valid.labels₂ {X : j.Transfer} {T : ℝ}
    (h : X.Valid T) : X.plan.second.labels ⊆ X.env.labels := by
  rw [h.labels,X.plan.side₂,Arm.labels,union_assoc]
  exact subset_union_right

end PathGrid

end CoulombBEC
