module

public import CoulombBEC.ExteriorCharge

/-!
# Integrating the exterior price on the endpoint weighted clock
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ B T M K : ℝ} {z : Site} {t : Finset Space} {I : Finset (Fin b.N)}

def exteriorBudget (B T K : ℝ) := 8 * exteriorPrice B T * K

theorem exteriorBudget_nn (B : ℝ) (ht : 1 ≤ T) (hk : 0 ≤ K) :
    0 ≤ exteriorBudget B T K :=
  mul_nonneg (mul_nonneg (by norm_num) (exteriorPrice_pos B ht).le) hk

namespace PathGrid

variable {j : PathGrid b τ} {y : j.Point} {r : j.Path} {o : j.Vertex}

theorem Managed.bill (h : j.Managed t I r y z K)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hf : j.Fine M) (hs : j.Sized B) (hb : 0 < B)
    (hl : 3*T < b.side/2) (ht : 1 ≤ T) (hr : 0 < j.cap) (hu : j.cap ≤ 1)
    (ho : j.Covers o z B T) (hn : ProbeNet t) (i : Fin b.N) :
    j.Budget B (j.passengerField I i r y o z)
      (exteriorBudget B T (K + j.burden t z r)) := by
  refine WindowNorm.assemble (v:=fun k ↦ exteriorPrice B T *
    (K + j.probeLoad t z k.castSucc.succ r))
    (fun k ↦ hf.exterior hs hb hl ht hr hu ho hn (h.control k) i) ?_
  have hp := exteriorPrice_pos B ht
  calc
    _ = 8 * exteriorPrice B T * ((∑ k, j.slice k) * K + j.burden t z r) := by
      rw [burden,travelLoad,sum_mul,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun k _ ↦ by unfold slice; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left h.nn (j.slice_total hτ hτ')) le_rfl) (by positivity)

end PathGrid

end CoulombBEC
