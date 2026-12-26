module

public import CoulombBEC.FixedExpense

/-!
# Separate the unit coefficient exactly when both record and hit set are empty
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

open Roof

variable [NeZero m] (same : Prop)

open scoped Classical in
def residue (U : Finset (Node n)) (z : Pair.Code U) (H : Finset (Fin m)) (p : j.Path) :=
  if ¬same ∧ H = ∅ then
    exp (C.bulkFee U z p) - flag (U = ∅)
  else exp (C.bulkFee U z p + C.heavyFee U z H p)

theorem residue_nn (hτ : 0 < τ) (U : Finset (Node n)) (z : Pair.Code U)
    (H : Finset (Fin m)) (p : j.Path) : 0 ≤ C.residue same U z H p := by
  rw [residue]
  split
  · exact sub_nonneg.mpr ((flag_le _).trans (Real.one_le_exp_iff.mpr (C.bulkFee_nn hτ U z p)))
  exact (exp_pos _).le

def residueSum (U : Finset (Node n)) (z : Pair.Code U) (p : j.Path) :=
  ∑ H ∈ (C.zone U).powerset,
    C.residue same U z H p * (g.selectionCap^2 * g.inverse b)^H.card

theorem residueSum_nn (hτ : 0 < τ) (U : Finset (Node n)) (z : Pair.Code U) (p : j.Path) :
    0 ≤ C.residueSum same U z p := by
  have hv := g.inverse_pos b
  exact sum_nonneg fun _ _ ↦ mul_nonneg (C.residue_nn same hτ _ _ _ _) (by positivity)

def remainder (U : Finset (Node n)) (p : j.Path) :=
  ∑ z ∈ Pair.marks U, C.residueSum same U z p

theorem remainder_nn (hτ : 0 < τ) (U : Finset (Node n)) (p : j.Path) :
    0 ≤ C.remainder same U p :=
  sum_nonneg fun _ _ ↦ C.residueSum_nn same hτ _ _ _

def overrun (p : j.Path) :=
  C.remainder same ∅ p +
    ∑ U ∈ nonemptyRecords C.risk (n/2),
      flag ((C.watch j).noted U p) * C.remainder same U p

theorem overrun_nn (hτ : 0 < τ) (p : j.Path) : 0 ≤ C.overrun same p :=
  add_nonneg (C.remainder_nn same hτ ∅ p)
    (sum_nonneg fun _ _ ↦ mul_nonneg (flag_nn _) (C.remainder_nn same hτ _ p))

theorem overrun_leaves (hτ : 0 < τ) (h : C.Recorded p U) (hp : Packed U)
    (hs : U ⊆ sites C.risk (n/2)) :
    C.remainder same U p ≤ C.overrun same p := by
  classical
  rw [overrun]
  by_cases he : U = ∅
  · rw [he]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ mul_nonneg (flag_nn _)
      (C.remainder_nn same hτ _ p))
  have hu : U ∈ nonemptyRecords C.risk (n/2) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨he,mem_powerset.mpr hs⟩,hp⟩
  refine le_add_of_nonneg_of_le (C.remainder_nn same hτ _ p) ?_
  refine le_trans ?_ (single_le_sum (f:=fun V ↦ flag ((C.watch j).noted V p) *
    C.remainder same V p) (fun _ _ ↦ mul_nonneg (flag_nn _) (C.remainder_nn same hτ _ p)) hu)
  rw [flag,ite_eq_left h.1,one_mul]

end Corridor

end CoulombBEC
