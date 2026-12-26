module

public import CoulombBEC.TicketProducts

/-!
# Integrating the cost for one code, with or without the no-hit term
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Gate

def hitRate (g : Gate) (τ : ℝ) := exp (g.tariffRate τ) * (g.selectionCap^2 * g.inverseRate)

theorem hitRate_pos (g : Gate) (τ : ℝ) : 0 < g.hitRate τ := by
  have := g.selectionCap_ge
  have := g.inverseRate_pos
  unfold hitRate
  positivity

end Gate

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

open Roof

variable {E : j.Tilt} (h : j.Soft E) (hc : j.ProbedCells E g n)
    (hu : ∀ v ∈ U, 0 < v.2)

variable [NeZero m]
    (hr : (C.watch j).Rare E.orig (g.rate*b.density)) (hp : Packed U)
    (hd : 2*g.costRate ≤ b.density)

def codeExponent (τ : ℝ) (U : Finset (Node n)) := -saving g b U +
  2*(g.costRate/b.density)*C.allowance τ U + g.tariffRate τ*(1+Roof.weight U)

include h hc hu hr hp hd

theorem hit_exp (same : Prop) (z : Pair.Code U) (H : Finset (Fin m)) :
    j.survey E (fun p ↦ flag ((C.watch j).noted U p) *
      (C.residue same U z H p * (g.selectionCap^2*g.inverse b)^H.card)) ≤
      6*exp (C.codeExponent τ U) * (g.hitRate τ/b.density)^H.card := by
  have he := C.marked_exp h hc hu hr hp hd same z H
  have hw : 0 ≤ g.selectionCap^2*g.inverse b := mul_nonneg (sq_nonneg _) (g.inverse_pos b).le
  have hx : exp (g.tariffRate τ) * (g.selectionCap^2 * g.inverse b) =
      g.hitRate τ / b.density := by
    rw [Gate.hitRate,Gate.inverse_eq,mul_div_assoc,mul_div_assoc]
  have hk : -saving g b U + (2*(g.costRate/b.density)*C.allowance τ U +
      impactAllowance g τ U H) = C.codeExponent τ U + g.tariffRate τ * H.card := by
    unfold codeExponent impactAllowance
    ring
  rw [hk] at he
  refine le_trans ?_ ((Expense.charge hw he).trans_eq (by rw [hx]))
  rw [mul_comm _ ((g.selectionCap^2*g.inverse b)^H.card),← PathGrid.survey_scale]
  exact le_of_eq (congrArg (j.survey E) (funext fun _ ↦ by ring))

theorem hit_family (same : Prop) (z : Pair.Code U) (V : Finset (Finset (Fin m))) :
    j.survey E (fun p ↦ flag ((C.watch j).noted U p) *
      (∑ H ∈ V, C.residue same U z H p * (g.selectionCap^2*g.inverse b)^H.card)) ≤
      6*exp (C.codeExponent τ U) * ∑ H ∈ V, (g.hitRate τ/b.density)^H.card := by
  simp only [mul_sum,PathGrid.survey_finset]
  exact sum_le_sum fun H _ ↦ C.hit_exp h hc hu hr hp hd same z H

theorem hit_all (same : Prop) (z : Pair.Code U) :
    j.survey E (fun p ↦ flag ((C.watch j).noted U p) * C.residueSum same U z p) ≤
      6*exp (C.codeExponent τ U + (g.hitRate τ/b.density)*(C.zone U).card) := by
  refine (C.hit_family h hc hu hr hp hd same z (C.zone U).powerset).trans ?_
  rw [exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Expense.subsets _
    (div_pos (g.hitRate_pos τ) b.density_pos).le) (by positivity)

end Corridor

end CoulombBEC
