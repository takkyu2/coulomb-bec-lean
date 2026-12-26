module

public import CoulombBEC.ReversedLoss
public import CoulombBEC.TransferOperator

/-!
# The last-bin profile and uniform bounds on coarse-cell weights
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

open MeasureTheory

def coverWeight (j : PathGrid b τ) (g : Gate) (z : Site) (a : j.Vertex) :=
  b.volume * reached b.side g.radius (meshSite a-z)

def coverScale (g : Gate) := volumeShell * (g.radius+1)^3

theorem coverScale_pos (g : Gate) : 0 < coverScale g :=
  mul_pos volumeShell_pos (pow_pos (add_pos g.radius_pos zero_lt_one) _)

theorem coverWeight_mean (hm : b.side/j.m.val ≤ 1) (g : Gate) (z : Site) :
    (𝔼 a, j.coverWeight g z a) ≤ coverScale g := by
  let f := reached b.side (g.radius+1)
  have hi : Integrable (fun x ↦ f (x-z)) volume := by
    simpa only [Function.comp_def,sub_eq_add_neg,f] using
      (measurePreserving_add_right volume (-z)).integrable_comp_of_integrable
        (reached_int b.side (g.radius+1))
  have hh (x : Site) : reached b.side g.radius (meshSite (meshIndex j.m.val x)-z) ≤ f (x-z) := by
    have hx := (meshIndex_radius j.m.val b.side_pos x).trans hm
    have he := radius_chain b.side_pos x z (meshSite (meshIndex j.m.val x))
    unfold f reached
    split <;> split <;> norm_num
    linarith
  unfold coverWeight
  rw [← mul_expect,← (site_mesh j.m.val).mean]
  have hu := integral_mono ((site_mesh j.m.val).int
    (fun a ↦ reached b.side g.radius (meshSite a-z))) hi hh
  rw [integral_sub_right_eq_self] at hu
  exact (mul_le_mul_of_nonneg_left hu b.vol_pos.le).trans
    (reached_volume b.side_pos (add_pos g.radius_pos zero_lt_one))

theorem coverWeight_at (j : PathGrid b τ) (g : Gate) (z : Site) (Y : j.Point)
    (i : Fin b.N) :
    j.coverWeight g z (Y i) = b.volume * flag (i ∈ j.binAt Y g.radius z) := by
  simp only [coverWeight,reached,flag,in_bin]

theorem coverWeight_nn (j : PathGrid b τ) (g : Gate) (z : Site) (a : j.Vertex) :
    0 ≤ j.coverWeight g z a := by
  unfold coverWeight reached
  have := b.vol_pos
  split <;> positivity

end PathGrid

end CoulombBEC
