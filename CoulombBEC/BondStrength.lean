module

public import CoulombBEC.TurnSupport
public import CoulombBEC.PairForceBounds
public import CoulombBEC.Clearance

/-!
# Absorbing the Coulomb derivatives into an integrable inverse distance
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ R ε : ℝ} {i j k l : Fin N} {X : Torus N} {p : Wave}

theorem product_gain {u v : ℂ} {A r C : ℝ}
    (h : ‖u‖ ≤ A*r) (ha : 0 ≤ A) (hh : r*‖v‖ ≤ C) : ‖u*v‖ ≤ A*C := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh ha)

namespace CutBand
variable (h : CutBand ℓ R ε)
include h

theorem incident_axis (hr : 0 < sep ℓ i j X) (a : Three) :
    sep ℓ i j X * ‖forceAxis ℓ R ε i j a X‖ ≤
      forceBudget * ballKernel ℓ R 1 (relativeSite i j X) := by
  by_cases hx : sep ℓ i j X ≤ R
  · rw [ballKernel,ballPower,← sep,Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr,hx⟩)]
    exact (mul_le_mul_of_nonneg_left (h.axis_estimate hr a).1 hr.le).trans_eq (by ring)
  rw [(h.axis_off (i:=i) (j:=j) (X:=X) (fun ha ↦ hx ha.2) a).eq_of_nhds,
    Pi.zero_apply,norm_zero,mul_zero]
  exact mul_nonneg forceBudget_nn (ballKernel_nn _ _ _ _)

theorem incident_hessian (hr : 0 < sep ℓ i j X) (a : Three) (c : Axis N) :
    sep ℓ i j X^2 * ‖pD ℓ c (forceAxis ℓ R ε i j a) X‖ ≤
      forceBudget * ballKernel ℓ R 1 (relativeSite i j X) := by
  by_cases hx : sep ℓ i j X ≤ R
  · rw [ballKernel,ballPower,← sep,Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr,hx⟩)]
    exact (mul_le_mul_of_nonneg_left ((h.axis_estimate hr a).2 c)
      (sq_nonneg _)).trans_eq (by field_simp)
  rw [(pD_off (h.axis_off (i:=i) (j:=j) (X:=X) (fun ha ↦ hx ha.2) a) ℓ c).eq_of_nhds,
    Pi.zero_apply,norm_zero,mul_zero]
  exact mul_nonneg forceBudget_nn (ballKernel_nn _ _ _ _)

end CutBand

theorem Clearance.positive (h : Clearance ℓ 0 X) (hn : i ≠ j) : 0 < sep ℓ i j X := by
  simpa using h i j hn

end CoulombBEC
