module

public import CoulombBEC.PairLayer
public import CoulombBEC.ExteriorBudget

/-!
# Exact neutral pair decomposition at a fixed time with fixed endpoint references
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ : ℝ}

namespace PathGrid

variable (j : PathGrid b τ)

def dipole (a c u v : j.Vertex) :=
  j.rhoGreen (a-c) - j.center (a-v) - j.center (c-u) + j.center (u-v)

def cloudPart (I : Finset (Fin b.N)) (x y : j.Point) :=
  (doubleLayer Iᶜ (fun i k ↦ j.rhoGreen (x i-x k)) -
    doubleLayer I (fun i k ↦ j.center (y i-y k))) / (4*b.density)

def remainderAt (x y : j.Point) (i k : Fin b.N) :=
  j.dipole (x i) (x k) (y i) (y k)

theorem rho_even (a : j.Vertex) : j.rhoGreen (-a) = j.rhoGreen a := by
  rw [rhoGreen,rhoGreen,map_neg,cappedGreen_even b.side_pos]

theorem center_symm (a c : j.Vertex) : j.center (a-c) = j.center (c-a) := by
  rw [center_eq,center,map_sub]

theorem rho_symm (a c : j.Vertex) : j.rhoGreen (a-c) = j.rhoGreen (c-a) := by
  rw [← j.rho_even (a-c),neg_sub]

theorem dipole_symm (a c u v : j.Vertex) : j.dipole a c u v = j.dipole c a v u := by
  rw [dipole,dipole,j.rho_symm a c,j.center_symm u v]
  ring

theorem remainder_sum (I : Finset (Fin b.N)) (x y : j.Point) :
    doubleLayer I (j.remainderAt x y) =
      doubleLayer I (fun i k ↦ j.rhoGreen (x i-x k)) -
        2 * doubleLayer I (fun i k ↦ j.center (x i-y k)) +
        doubleLayer I (fun i k ↦ j.center (y i-y k)) :=
  doubleLayer_residual I _ (fun i k ↦ j.center (x i-y k)) _

theorem external_sum (I : Finset (Fin b.N)) (x y : j.Point) :
    (∑ i ∈ I, j.externalAt I i x y (x i)) =
      ((∑ i ∈ I, ∑ k ∈ Iᶜ, j.rhoGreen (x i-x k)) +
        doubleLayer I (fun i k ↦ j.center (x i-y k))) / (2*b.density) := by
  simp only [externalAt,← sum_div,sum_add_distrib,doubleLayer]

theorem decompose (I : Finset (Fin b.N)) (x y : j.Point) :
    cappedEnergy b j.cap (meshConfig x) =
    j.cloudPart I x y + (∑ i ∈ I, j.externalAt I i x y (x i)) +
      doubleLayer I (j.remainderAt x y) / (4*b.density) := by
  have he : cappedEnergy b j.cap (meshConfig x) =
      (4*b.density)⁻¹ * doubleLayer univ (fun i k ↦ j.rhoGreen (x i-x k)) := by
    simp only [cappedEnergy,pairPotential,relativeSite,doubleLayer,rhoGreen,map_sub]
    rfl
  rw [he,doubleLayer_partition _ I (fun i k ↦ j.rho_symm (x i) (x k)),
    j.external_sum,j.remainder_sum,cloudPart]
  ring

end PathGrid

end CoulombBEC
