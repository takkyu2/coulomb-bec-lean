module

public import CoulombBEC.OrdinaryHits

/-!
# Total error after complete summation on the two lanes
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

variable {E : j.Tilt} (h : j.Soft E) (hc : j.ProbedCells E g n)
    (hu : ∀ v ∈ U, 0 < v.2)

variable [NeZero m] (hr : (C.watch j).Rare E.orig (g.rate*b.density)) (hd : g.Funded b τ)

include h hc hr hd

theorem ordinary (same : Prop) :
    j.survey E (C.remainder same ∅) ≤
      g.prefactor τ * (flag same + 2*C.sizeExpense τ) * exp (C.sizeExpense τ) := by
  by_cases hs : same
  · have he := C.record_term (U:=∅) h hc hr hd same (by simp) (empty_packed n)
    simp only [C.no_record,one_mul,Roof.weight,sum_empty,Nat.cast_zero,mul_zero,exp_zero,mul_one]
      at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    rw [flag_yes hs]
    exact le_mul_of_one_le_right (by linarith only [g.prefactor_ge τ])
      (le_add_of_nonneg_right (mul_nonneg zero_le_two (C.size_pos τ).le))
  have hh (z : Pair.Code (∅ : Finset (Node n))) (_ : z ∈ Pair.marks ∅) :
      j.survey E (C.residueSum same ∅ z) ≤
      g.prefactor τ * (flag same + 2*C.sizeExpense τ) * exp (C.sizeExpense τ) := by
    have he : (∅ : Finset (Fin m)) ∈ (C.zone ∅).powerset :=
      mem_powerset.mpr (empty_subset _)
    have split_sum (p : j.Path) : C.residueSum same ∅ z p = C.residue same ∅ z ∅ p +
        ∑ H ∈ (C.zone ∅).powerset.erase ∅, C.residue same ∅ z H p *
          (g.selectionCap^2*g.inverse b)^H.card := by
      rw [residueSum,← add_sum_erase _ _ he,card_empty,pow_zero,mul_one]
    rw [funext split_sum,PathGrid.survey_add,flag_no hs,zero_add]
    linarith only [C.ordinary_clean h hc hd z same hs,C.ordinary_other h hc hr hd z same]
  change j.survey E (fun p ↦ ∑ z ∈ Pair.marks (∅ : Finset (Node n)), C.residueSum same ∅ z p) ≤ _
  rw [PathGrid.survey_finset]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hv := C.size_pos τ
  have hg := g.prefactor_ge τ
  have hf := flag_nn same
  apply mul_le_of_le_one_left (by positivity)
  exact (Pair.marks_size (by simp)).trans (by simp [Roof.weight])

theorem overrun_bound (same : Prop) :
    j.survey E (C.overrun same) ≤
      g.prefactor τ * (flag same + 3*C.sizeExpense τ) * exp (2*C.sizeExpense τ) := by
  have hv := C.size_pos τ
  have hg := g.prefactor_ge τ
  have hf := flag_nn same
  unfold overrun
  rw [PathGrid.survey_add]
  refine (add_le_add (C.ordinary h hc hr hd same) (C.rare_sum h hc hr hd same)).trans ?_
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show C.sizeExpense τ ≤ 2*C.sizeExpense τ by linarith))
    (show 0 ≤ g.prefactor τ * (flag same + 2*C.sizeExpense τ) by positivity)
  linarith only [he]

end Corridor

end CoulombBEC
