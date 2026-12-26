module

public import CoulombBEC.RetainedMoves
public import CoulombBEC.TransferExpansion
public import CoulombBEC.ShortBudget

/-!
# The short-track label corrections conditional on the arrival point
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

open Turn

def labelMean (j : PathGrid b τ) (E : ℝ) : Tags b.N j.Vertex :=
  fun Y i ↦ j.conditional E Y (fun x ↦ j.centeredTag (x i))

def labelPair (j : PathGrid b τ) (E : ℝ) : Twins b.N j.Vertex :=
  fun Y i k ↦ j.conditional E Y (fun x ↦ j.centeredTag (x i) * j.centeredTag (x k))

theorem one_center (hv : j.Valid E) (hτ : 0 < τ) :
    j.keepOne E = mark (j.arrival E) (fun Y i ↦ j.shortMean + j.labelMean E Y i) := by
  funext Y i
  rw [keepOne,mark,mul_add,labelMean,← flux_cond hv hτ,arrival_eq_flux hv.1,
    mul_comm _ j.shortMean,← flux_scale,← flux_add]
  congr 1
  funext x
  rw [centeredTag]
  ring

theorem two_center (hv : j.Valid E) (hτ : 0 < τ) :
    j.keepTwo E = marks (j.arrival E) (fun Y i k ↦ j.shortMean^2 +
      j.shortMean*j.labelMean E Y k + j.shortMean*j.labelMean E Y i + j.labelPair E Y i k) := by
  funext Y i k
  rw [keepTwo,marks,mul_add,mul_add,mul_add,mul_left_comm (j.arrival E Y) j.shortMean,
    mul_left_comm (j.arrival E Y) j.shortMean,labelMean,labelMean,labelPair,
    ← flux_cond hv hτ,← flux_cond hv hτ,← flux_cond hv hτ,arrival_eq_flux hv.1,
    mul_comm _ (j.shortMean^2),← flux_scale,← flux_scale,← flux_scale,
    ← flux_add,← flux_add,← flux_add]
  congr 1
  funext x
  rw [centeredTag,centeredTag]
  ring

end PathGrid

end CoulombBEC
