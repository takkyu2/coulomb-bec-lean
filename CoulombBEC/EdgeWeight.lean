module

public import CoulombBEC.Clearance
public import CoulombBEC.CrowdedRow

/-!
# A two and three particle majorant with the regulator removed
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def edgeWeight (ℓ R : ℝ) (i j : Fin N) (X : Torus N) :=
  ballKernel ℓ R 1 (relativeSite i j X) +
    (annKernel ℓ (R/4) R (relativeSite i j X) + spill ℓ R i j X)

theorem edgeWeight_nn (ℓ R : ℝ) (i j : Fin N) (X : Torus N) :
    0 ≤ edgeWeight ℓ R i j X :=
  add_nonneg (ballKernel_nn _ _ _ _) (add_nonneg (annKernel_nn _ _ _ _)
    (spill_bounds _ _ _ _ _).1)

theorem edge_ball (hr : 0 < sep ℓ i j X) (hx : sep ℓ i j X ≤ R) :
    (sep ℓ i j X)⁻¹ ≤ edgeWeight ℓ R i j X := by
  refine le_add_of_le_of_nonneg ?_ (add_nonneg (annKernel_nn _ _ _ _)
    (spill_bounds _ _ _ _ _).1)
  rw [ballKernel,ballPower,← sep,Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr,hx⟩)]
  exact le_of_eq (by field_simp)

theorem edge_outer (hr : 0 < sep ℓ i j X) (hx : sep ℓ i j X ≤ R)
    (he : ¬(sep ℓ i j X ≤ R/4 ∧ isolation ℓ 0 i j X < 1/2 ∧ isolation ℓ 0 j i X < 1/2)) :
    (sep ℓ i j X ^ 2)⁻¹ ≤ edgeWeight ℓ R i j X := by
  refine le_add_of_nonneg_of_le (ballKernel_nn _ _ _ _) ?_
  by_cases hy : sep ℓ i j X ≤ R/4
  · refine le_add_of_nonneg_of_le (annKernel_nn _ _ _ _) ?_
    have hi : ballKernel ℓ R 0 (relativeSite i j X) = (sep ℓ i j X ^ 2)⁻¹ := by
      rw [ballKernel,ballPower,← sep,Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr,hx⟩),pow_zero,one_div]
    by_cases hz : 1/2 ≤ isolation ℓ 0 i j X
    · refine le_add_of_le_of_nonneg ?_ (gatedForce_bounds _ _ _ _ _).1
      rw [gatedForce,ite_eq_left hz,hi]
    refine le_add_of_nonneg_of_le (gatedForce_bounds _ _ _ _ _).1 ?_
    have hh : 1/2 ≤ isolation ℓ 0 j i X := le_of_not_gt fun hk ↦ he ⟨hy,not_le.mp hz,hk⟩
    rw [gatedForce,ite_eq_left hh,← hi,ballKernel,ballKernel,← sep,← sep,sep_swap ℓ i j X]
  refine le_add_of_le_of_nonneg ?_ (spill_bounds _ _ _ _ _).1
  rw [annKernel,annPower,← sep,Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨not_le.mp hy,hx⟩)]

def edgeCost (r : ℝ) := innerCost * r + outerCost

theorem edgeCost_nn (ℓ : ℝ) (p : Wave) : 0 ≤ edgeCost (radius ℓ p) :=
  add_nonneg (mul_nonneg innerCost_nn (radius_nonneg _ _)) outerCost_nn

end CoulombBEC
