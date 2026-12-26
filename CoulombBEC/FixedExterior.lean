module

public import CoulombBEC.DipoleLayer

/-!
# The common part and each one-body field depend only on unselected trajectories
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {I : Finset (Fin b.N)}
    {x x' : j.Point} {r r' : j.Path}

def Frozen (j : PathGrid b τ) (I : Finset (Fin b.N)) (x x' : j.Point) :=
  ∀ k ∉ I, x k = x' k

def Shares (j : PathGrid b τ) (I : Finset (Fin b.N)) (r r' : j.Path) :=
  ∀ k, j.Frozen I (j.mid r k) (j.mid r' k)

theorem Frozen.part (h : j.Frozen I x x') (y : j.Point) :
    j.cloudPart I x y = j.cloudPart I x' y := by
  have he : doubleLayer Iᶜ (fun i k ↦ j.rhoGreen (x i-x k)) =
      doubleLayer Iᶜ (fun i k ↦ j.rhoGreen (x' i-x' k)) :=
    sum_congr rfl fun i hi ↦ sum_congr rfl fun k hk ↦ by
      dsimp only
      rw [h _ (mem_compl.mp hi),h _ (mem_compl.mp (mem_erase.mp hk).2)]
  rw [cloudPart,cloudPart,he]

theorem Frozen.anchor (h : j.Frozen I x x') (y : j.Point) (i : Fin b.N) (z : Site) :
    j.anchor I i x y z = j.anchor I i x' y z := by
  have he : sourceLayer b Iᶜ (meshConfig x) z = sourceLayer b Iᶜ (meshConfig x') z := by
    refine sum_congr rfl fun k hk ↦ ?_
    change centerKernel b (meshSite (x k)-z) = centerKernel b (meshSite (x' k)-z)
    rw [h k (mem_compl.mp hk)]
  rw [PathGrid.anchor,PathGrid.anchor,sparseBase,sparseBase,he]

theorem Frozen.externalAt (h : j.Frozen I x x') (y : j.Point) (i : Fin b.N) (a : j.Vertex) :
    j.externalAt I i x y a = j.externalAt I i x' y a := by
  have he : (∑ k ∈ Iᶜ, j.rhoGreen (a-x k)) = ∑ k ∈ Iᶜ, j.rhoGreen (a-x' k) :=
    sum_congr rfl fun k hk ↦ by rw [h k (mem_compl.mp hk)]
  rw [PathGrid.externalAt,PathGrid.externalAt,he]

theorem Shares.field (h : j.Shares I r r') (y : j.Point) (i : Fin b.N)
    (o : j.Vertex) (z : Site) :
    j.passengerField I i r y o z = j.passengerField I i r' y o z := by
  funext k a
  simp only [passengerField,exterior,(h k).anchor y,(h k).externalAt y]

def fixedPart (j : PathGrid b τ) (I : Finset (Fin b.N)) (x y : j.Point)
    (z : Fin b.N → Site) :=
  j.cloudPart I x y + ∑ i ∈ I, j.anchor I i x y (z i)

theorem Frozen.fixed (h : j.Frozen I x x') (y : j.Point) (z : Fin b.N → Site) :
    j.fixedPart I x y z = j.fixedPart I x' y z := by
  rw [fixedPart,fixedPart,h.part y]
  exact congrArg _ (sum_congr rfl fun i _ ↦ h.anchor y i (z i))

end PathGrid

end CoulombBEC
