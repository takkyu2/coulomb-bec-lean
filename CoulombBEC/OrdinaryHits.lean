module

public import CoulombBEC.RecordAverages

/-!
# No-record contribution with a separate bound for the empty hit set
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

omit [NeZero m] in
theorem no_record (j : PathGrid b τ) (p : j.Path) : flag ((C.watch j).noted ∅ p) = 1 :=
  flag_yes fun v hv ↦ (notMem_empty v hv).elim

omit [NeZero n] [NeZero m] in
theorem empty_packed (n : ℕ) : Packed (∅ : Finset (Node n)) := by
  simp [Packed]

include h hc hd in
theorem ordinary_clean (z : Pair.Code (∅ : Finset (Node n))) (same : Prop) (hs : ¬same) :
    j.survey E (fun p ↦ C.residue same ∅ z ∅ p) ≤
      g.prefactor τ * C.sizeExpense τ * exp (C.sizeExpense τ) := by
  have hv := (div_pos g.costRate_pos b.density_pos).le
  have hv' : g.costRate/b.density ≤ 1 := by
    rw [div_le_one b.density_pos]
    linarith only [hd.fees,g.costRate_pos]
  have ht := g.tariffRate_ge τ
  have hw := C.scale_nn ∅
  have hh : g.costRate/b.density * (g.tariffRate τ*C.scale ∅) ≤ C.sizeExpense τ :=
    (le_add_of_nonneg_right (mul_nonneg (div_pos (g.hitRate_pos τ) b.density_pos).le
      (Nat.cast_nonneg _))).trans (C.empty_rates τ)
  simp only [residue,ite_eq_left (show ¬same ∧ (∅ : Finset (Fin m)) = ∅ from ⟨hs,rfl⟩),
    flag_yes trivial,bulkFee]
  refine (C.basic_error (U:=∅) h hc (by simp) hv hv' z).trans ?_
  rw [mul_assoc (3:ℝ)]
  exact mul_le_mul (mul_le_mul (g.prefactor_ge τ) hh (by positivity)
    (by linarith only [g.prefactor_ge τ])) (exp_le_exp.mpr hh) (exp_pos _).le
    (mul_nonneg (by linarith only [g.prefactor_ge τ]) (C.size_pos τ).le)

include h hc hr hd in
theorem ordinary_other (z : Pair.Code (∅ : Finset (Node n))) (same : Prop) :
    j.survey E (fun p ↦ ∑ H ∈ (C.zone ∅).powerset.erase ∅,
      C.residue same ∅ z H p * (g.selectionCap^2*g.inverse b)^H.card) ≤
        g.prefactor τ * C.sizeExpense τ * exp (C.sizeExpense τ) := by
  have he := C.hit_family (U:=∅) h hc (by simp) hr (empty_packed n) hd.fees same z
    ((C.zone ∅).powerset.erase ∅)
  simp only [C.no_record,one_mul] at he
  have hv := (div_pos (g.hitRate_pos τ) b.density_pos).le
  have hx : g.hitRate τ/b.density * (C.zone ∅).card ≤ C.sizeExpense τ :=
    (le_add_of_nonneg_left (mul_nonneg (div_pos g.costRate_pos b.density_pos).le
      (mul_nonneg (zero_le_one.trans (g.tariffRate_ge τ)) (C.scale_nn _)))).trans (C.empty_rates τ)
  refine (he.trans (mul_le_mul_of_nonneg_left (Expense.hits _ hv) (by positivity))).trans ?_
  have hb := mul_le_mul (C.empty_power hd) hx (by positivity)
    (mul_nonneg (by linarith only [g.prefactor_ge τ]) (exp_pos _).le)
  rw [exp_add] at hb
  linarith only [hb]

end Corridor

end CoulombBEC
