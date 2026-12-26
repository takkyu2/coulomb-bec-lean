module

public import CoulombBEC.GateCondition
public import CoulombBEC.ShortExcursion

/-!
# Rounding the finite-time product Haar space and evaluating its coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators
variable {N n : ℕ} {m : ℕ+} {ε : ℝ}

abbrev History (N n : ℕ) := Fin (n+2) → Torus N

def roundPath (m : ℕ+) (X : History N n) : Fin (n+2) → Sites N m :=
  fun i ↦ meshLabels m.val (X i)

def expandPath : (Fin (n+2) → Sites N m) →+ History N n where
  toFun x := fun i ↦ meshConfig (x i)
  map_zero' := funext fun _ ↦ map_zero meshConfig
  map_add' x y := funext fun i ↦ map_add meshConfig (x i) (y i)

theorem history_mesh (m : ℕ+) (N n : ℕ) :
    HaarMesh (roundPath (N:=N) (n:=n) m) expandPath := by
  refine ⟨fun x ↦ ?_,fun X x ↦ funext fun i ↦ meshLabels_add (X i) (x i)⟩
  rw [show {X : History N n | roundPath m X = x} =
    ⋂ i, {X : History N n | meshLabels m.val (X i) = x i} by
      ext; simp [funext_iff,roundPath]]
  exact MeasurableSet.iInter fun i ↦ (meshLabels_meas (x i)).preimage (measurable_pi_apply i)

theorem history_close {H : History N n → ℝ} (hh : Continuous H) (he : 0 < ε) :
    ∀ᶠ m : ℕ+ in atTop, ∀ X, |H (expandPath (roundPath m X)) - H X| ≤ ε := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hh) ε he
  filter_upwards [partition_fine hd] with m hm X
  rw [abs_sub_comm,← Real.dist_eq]
  refine le_of_lt (hδ (lt_of_le_of_lt ?_ hm))
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 1/(2*m.val))).mpr
  intro i
  simpa only [dist_eq_norm] using! meshLabels_dist m.val (X i)

theorem time_sample (N : ℕ) (i : Fin (n+2)) :
    MeasurePreserving (fun X : History N n ↦ X i) volume volume :=
  measurePreserving_eval (fun _ ↦ (volume : Measure (Torus N))) i

theorem time_sq_int {F : FieldFn N} (hf : MemLp F 2 volume) (i : Fin (n+2)) :
    Integrable (fun X : History N n ↦ ‖F (X i)‖^2) volume :=
  ((time_sample N i).integrable_comp (normSq_int hf).1).mpr (normSq_int hf)

theorem time_sq {F : FieldFn N} (hf : MemLp F 2 volume) (i : Fin (n+2)) :
    (∫ X : History N n, ‖F (X i)‖^2) = normSq F := by
  have h := time_sample N i
  exact (integral_map h.measurable.aemeasurable (f:=fun x ↦ ‖F x‖^2)
    (by rw [h.map_eq]; exact (normSq_int hf).1)).symm.trans (by rw [h.map_eq]; rfl)

end CoulombBEC
