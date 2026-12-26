module

public import CoulombBEC.SpatialMesh

/-!
# One-site and many-body rounding, uniform in the number of coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {m N : ℕ} [NeZero m]

def meshSite : Cell m →+ Site where
  toFun x := fun j ↦ ZMod.toAddCircle (x j)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

def meshConfig : (Fin N → Cell m) →+ Torus N where
  toFun x := fun a ↦ meshSite (x a.1) a.2
  map_zero' := funext fun _ ↦ map_zero ZMod.toAddCircle
  map_add' _ _ := funext fun _ ↦ map_add ZMod.toAddCircle _ _

def meshIndex (m : ℕ) [NeZero m] (X : Site) : Cell m := fun j ↦ circleIndex m (X j)

def meshLabels (m : ℕ) [NeZero m] (X : Torus N) : Fin N → Cell m :=
  fun i ↦ meshIndex m (site X i)

theorem meshIndex_add (X : Site) (j : Cell m) :
    meshIndex m (X + meshSite j) = meshIndex m X + j :=
  funext fun i ↦ circleIndex_shift m (X i) (j i)

theorem meshLabels_add (X : Torus N) (j : Fin N → Cell m) :
    meshLabels m (X + meshConfig j) = meshLabels m X + j :=
  funext fun i ↦ meshIndex_add (site X i) (j i)

theorem meshIndex_meas (j : Cell m) : MeasurableSet {X : Site | meshIndex m X = j} := by
  simp only [funext_iff,Set.ofPred_forall]
  exact MeasurableSet.iInter fun a ↦ (circleIndex_fiber m (j a)).preimage (measurable_pi_apply a)

theorem meshLabels_meas (j : Fin N → Cell m) :
    MeasurableSet {X : Torus N | meshLabels m X = j} := by
  rw [show {X : Torus N | meshLabels m X = j} =
    ⋂ i, {X : Torus N | meshLabels m X i = j i} by ext; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ (meshIndex_meas (j i)).preimage (continuous_site i).measurable

theorem meshIndex_dist (m : ℕ) [NeZero m] (z : Site) :
    dist z (meshSite (meshIndex m z)) ≤ 1/(2*m:ℝ) := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 1/(2*m))).mpr
  intro j
  change ‖z j - ZMod.toAddCircle (circleIndex m (z j))‖ ≤ _
  rw [circleIndex_spec,sub_sub_cancel]
  exact circleError_bound m _

theorem meshLabels_dist (m : ℕ) [NeZero m] (X : Torus N) :
    dist X (meshConfig (meshLabels m X)) ≤ 1/(2*m:ℝ) := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 1/(2*m))).mpr
  intro j
  change ‖X j - ZMod.toAddCircle (circleIndex m (X j))‖ ≤ _
  rw [circleIndex_spec,sub_sub_cancel]
  exact circleError_bound m _

theorem meshIndex_radius (m : ℕ) [NeZero m] {ℓ : ℝ} (hl : 0 < ℓ) (z : Site) :
    siteRadius ℓ (z - meshSite (meshIndex m z)) ≤ ℓ/m := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  apply le_of_sq_le_sq _ (by positivity)
  rw [radius_sq]
  have h : (∑ i, ‖(z - meshSite (meshIndex m z)) i‖^2) ≤ ∑ _i : Fin 3, (1/(2*m:ℝ))^2 := by
    apply sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖z i - ZMod.toAddCircle (circleIndex m (z i))‖ ≤ _
    rw [circleIndex_spec,sub_sub_cancel]
    exact circleError_bound m _
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  field_simp
  norm_num

end CoulombBEC
