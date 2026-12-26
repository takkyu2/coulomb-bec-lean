module

public import CoulombBEC.ExternalPotential
public import CoulombBEC.WeightedField

/-!
# A common exterior for tagged path replacements
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ K : ℝ} {z : Site} {t : Finset Space} {I : Finset (Fin b.N)}

namespace PathGrid

variable {j : PathGrid b τ} {y : j.Point} {r : j.Path}

def slice (j : PathGrid b τ) (k : Fin j.n) := timeSlice j.s k / 8
def burden (j : PathGrid b τ) (t : Finset Space) (z : Site) (r : j.Path) :=
  j.travelLoad t z j.slice r

theorem slice_nn (j : PathGrid b τ) (hτ : 0 < τ) (k : Fin j.n) : 0 ≤ j.slice k :=
  div_nonneg (timeSlice_nn (j.step_pos hτ) k) (by norm_num)

theorem slice_total (j : PathGrid b τ) (hτ : 0 < τ) (hu : τ ≤ 1) :
    (∑ k, j.slice k) ≤ 1 := by
  simp only [slice,← sum_div,div_le_iff₀ (show (0:ℝ)<8 by norm_num),one_mul]
  exact timeSlice_total (j.step_pos hτ) (by push_cast; rw [j.duration]; exact hu)

theorem burden_nn (j : PathGrid b τ) (hτ : 0 < τ) (t : Finset Space) (z : Site) (r : j.Path) :
    0 ≤ j.burden t z r := j.travel_nn _ _ (j.slice_nn hτ) _

def mid (j : PathGrid b τ) (r : j.Path) (k : Fin j.n) := r k.castSucc.succ

def passengerField (j : PathGrid b τ) (I : Finset (Fin b.N)) (i : Fin b.N)
    (r : j.Path) (y : j.Point) (o : j.Vertex) (z : Site) : j.Background :=
  fun k ↦ j.exterior I i (j.mid r k) y o z

structure Managed (j : PathGrid b τ) (t : Finset Space) (I : Finset (Fin b.N)) (r : j.Path)
    (y : j.Point) (z : Site) (K : ℝ) : Prop where
  nn : 0 ≤ K
  probes : ∀ v ∈ t, |fieldIncrement b z v (meshConfig (j.finish r))| ≤ K
  occupancy : ∀ k, rayCount b I (meshConfig (j.mid r k)) z ≤ K * b.density
  target : rayCount b I (meshConfig y) z ≤ K * b.density

theorem Managed.control (h : j.Managed t I r y z K) (k : Fin j.n) :
    SourceControl b t I (meshConfig (j.mid r k)) (meshConfig y) z
      (K + j.probeLoad t z k.castSucc.succ r) := by
  let X := meshConfig (j.finish r)
  let Y := meshConfig (j.mid r k)
  have hp : 0 ≤ probeChange b t z X Y := probeChange_nn ..
  have hd := localDensity_nn (b:=b) z Y
  have he : j.probeLoad t z k.castSucc.succ r = localDensity b z Y + probeChange b t z X Y := rfl
  have hK : K * b.density ≤ (K + j.probeLoad t z k.castSucc.succ r) * b.density :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (he.symm ▸ add_nonneg hd hp)) b.density_pos.le
  refine ⟨fun v hv ↦ ?_,?_,(h.occupancy _).trans hK,h.target.trans hK⟩
  · rw [he]
    have hh := probeChange_le (b:=b) z X Y hv
    have ha : |fieldIncrement b z v Y| ≤ |fieldIncrement b z v X| +
        |fieldIncrement b z v X - fieldIncrement b z v Y| := by
      simpa only [sub_sub_cancel] using abs_sub (fieldIncrement b z v X)
        (fieldIncrement b z v X - fieldIncrement b z v Y)
    exact ha.trans (add_le_add (h.probes v hv) (hh.trans (le_add_of_nonneg_left hd)))
  · rw [he]
    exact (le_add_of_nonneg_right hp).trans (le_add_of_nonneg_left h.nn)

end PathGrid

end CoulombBEC
