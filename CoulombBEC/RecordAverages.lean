module

public import CoulombBEC.ExpenseExponent

/-!
# Nonempty records, including records coinciding with hit sets, are exponentially cheap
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

theorem record_term (same : Prop) (hu : ∀ v ∈ U, 0 < v.2) (hp : Packed U) :
    j.survey E (fun p ↦ flag ((C.watch j).noted U p)*C.remainder same U p) ≤
      g.prefactor τ * exp (C.sizeExpense τ) *
        exp (-(g.rate*b.density/8+3)*(Roof.weight U:ℝ)) := by
  have he := sum_le_sum (s:=Pair.marks U) fun z _ ↦
    C.hit_all h hc hu hr hp hd.fees same z
  rw [sum_const,nsmul_eq_mul] at he
  simp only [remainder,mul_sum,PathGrid.survey_finset]
  exact he.trans ((mul_le_mul_of_nonneg_right (Pair.marks_size hu) (by positivity)).trans
    (C.power_cost hd hu))

theorem rare_sum (same : Prop) :
    j.survey E (fun p ↦ ∑ U ∈ nonemptyRecords C.risk (n/2),
      flag ((C.watch j).noted U p)*C.remainder same U p) ≤
      g.prefactor τ*C.sizeExpense τ * exp (2*C.sizeExpense τ) := by
  classical
  have hh (U) (hu : U ∈ nonemptyRecords C.risk (n/2)) :
      j.survey E (fun p ↦ flag ((C.watch j).noted U p)*C.remainder same U p) ≤
      g.prefactor τ * exp (C.sizeExpense τ) * exp (-(g.rate*b.density/8+3)*(Roof.weight U:ℝ)) := by
    obtain ⟨hs,hp⟩ := mem_filter.mp hu
    exact C.record_term h hc hr hd same
      (fun v hv ↦ (at_site.mp (mem_powerset.mp (mem_erase.mp hs).2 hv)).2.1) hp
  have he := sum_le_sum hh
  rw [← mul_sum] at he
  rw [PathGrid.survey_finset]
  have hg := g.prefactor_ge τ
  have ht := g.rate_pos
  have hb := b.density_pos
  have hq := nonempty_records (show 0 ≤ g.rate*b.density/8 by positivity) C.risk_nn (n/2)
  have hx := (hq.trans (sub_le_sub (exp_le_exp.mpr (C.hazard_le_size τ)) le_rfl)).trans
    (Expense.exp_sub_one _)
  exact (he.trans (mul_le_mul_of_nonneg_left hx (by positivity))).trans_eq
    (by rw [two_mul,exp_add]; ring)

end Corridor

end CoulombBEC
