module

public import CoulombBEC.FourConfigurations

/-!
# The four-sample comparison on an arbitrary finite Coulomb path grid
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T l : ℝ} {j : PathGrid b τ}
    {p : SelectionPair (Fin b.N)} {D P Q Z : j.BridgeData}

theorem BridgeData.switch {a : Arm (Fin b.N)} {U : Finset (Fin b.N)}
    (h : P.along T a) (he : U = a.fixed ∪ a.kept ∪ a.alone)
    (hf : P.same D a.fixed) (hk : P.same Z a.kept) (u : j.Point) :
    Comparison a.labels a.kept (P.lawOn U u) (D.lawOn a.fixed u)
      (Z.lawOn a.kept u) (P.reserve a.alone) (P.oneLoss T u a) := by
  rw [← hf.eq u,← hk.eq u]
  exact Chamber.comparison h u he rfl

theorem BridgeData.always (D : j.BridgeData) (s : Finset (Fin b.N)) : D.same D s :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem Four.square (h : Four T p D P Q Z) (hm : D.matchedMass P Q Z p l) (u : j.Point) :
    SquareBound p.first.labels p.second.labels p.first.kept p.second.kept
      (D.lawOn p.all u) (P.lawOn p.all u) (Q.lawOn p.all u) (Z.lawOn p.all u)
      (D.priceSquare P Q Z T u p l) := by
  have hP := BridgeData.switch h.changed₁ p.side₁ h.fixed₁ h.kept₁ u
  have hQ := BridgeData.switch h.changed₂ p.side₂ h.fixed₂ h.kept₂ u
  have h₁ := BridgeData.switch h.open₁ p.side₁ (D.always _) (D.always _) u
  have h₂ := BridgeData.switch h.open₂ p.side₂ (D.always _) (D.always _) u
  have hZ : j.Chamber T p.first.kept p.second.kept p.alone Z.terminal Z.law Z.price := h.reverse
  have hz : ∀ x, 0 ≤ Z.lawOn p.all u x := by
    rw [p.whole]
    exact hZ.active.group _ _
  exact hP.square h₁ hQ h₂ (Z.uses _ _) (Z.uses _ _) hZ.split.separate
    (Chamber.proposal h.proposed u p.whole) hZ.mass_nn hz
    (hZ.integrated u p.whole) hm

end PathGrid

end CoulombBEC
