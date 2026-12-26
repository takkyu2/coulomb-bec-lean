module

public import CoulombBEC.SlabTransfers
public import CoulombBEC.TaggedOperators

/-!
# The short-track transforms without the route acceptance flags
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

open Turn

def keepOne (j : PathGrid b τ) (E : ℝ) (z : j.Point) (i : Fin b.N) :=
  j.flux E z (fun x ↦ j.retained (x i))

def keepTwo (j : PathGrid b τ) (E : ℝ) (z : j.Point) (i k : Fin b.N) :=
  j.flux E z (fun x ↦ j.retained (x i) * j.retained (x k))

def firstMove (j : PathGrid b τ) (E : ℝ) (u v : j.Vertex → ℝ) :=
  Turn.single u v (j.keepOne E)

def secondMove (j : PathGrid b τ) (E : ℝ) (u v : j.Vertex → ℝ) :=
  Turn.double u v (j.keepTwo E)

theorem keepTwo_eq (j : PathGrid b τ) (E : ℝ) (z : j.Point) (i k : Fin b.N) :
    j.flux E z (j.leading i k) = flag (i ≠ k) * j.keepTwo E z i k := by
  unfold leading
  exact j.flux_scale E z _ _

theorem first_nn (hv : j.Valid E) (hτ : 0 < τ) {u v : j.Vertex → ℝ}
    (ha : ∀ x, 0 ≤ u x) (hb : ∀ x, 0 ≤ v x) (Y : j.Point) : 0 ≤ j.firstMove E u v Y :=
  Finset.expect_nonneg fun _ _ ↦ mul_nonneg (Turn.toll_nn ha hb _ _)
    (flux_nn hv hτ _ fun _ ↦ flag_nn _)

theorem second_nn (hv : j.Valid E) (hτ : 0 < τ) {u v : j.Vertex → ℝ}
    (ha : ∀ x, 0 ≤ u x) (hb : ∀ x, 0 ≤ v x) (Y : j.Point) : 0 ≤ j.secondMove E u v Y :=
  Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (Turn.toll_nn ha hb _ _) (Turn.toll_nn ha hb _ _))
      (mul_nonneg (flag_nn _) (flux_nn hv hτ _ fun _ ↦ mul_nonneg (flag_nn _) (flag_nn _)))

end PathGrid

end CoulombBEC
