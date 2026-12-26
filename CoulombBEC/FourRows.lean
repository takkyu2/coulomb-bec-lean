module

public import CoulombBEC.CurveMoments

/-!
# Field integrals of the four rows used by a fixed code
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

include h hc

theorem tally_moment (r : Rides n m) (A : Finset (Fin m)) :
    j.survey E (fun p ↦ exp (80*C.tally r (j.loadAt g p) A)) ≤
      exp (1+2*g.momentCost τ * (A.card+2)) := by
  have ht := g.momentCost_ge τ
  have ha : 0 ≤ g.momentCost τ * (A.card+2) := by positivity
  let X := fun p : j.Path ↦ (C.left r.1).tally (j.loadAt g p) A
  let Y := fun p : j.Path ↦ (C.right r.2).tally (j.loadAt g p) A
  have hx : j.survey E (fun p ↦ exp (2*(80*X p))) ≤ exp (g.momentCost τ * (A.card+2)) := by
    simp only [← mul_assoc (2:ℝ) 80,show (2:ℝ)*80=160 by norm_num]
    exact Detour.row_moment C.grid hc _ _ _
  have hy : j.survey E (fun p ↦ exp (2*(80*Y p))) ≤ exp (g.momentCost τ * (A.card+2)) := by
    simp only [← mul_assoc (2:ℝ) 80,show (2:ℝ)*80=160 by norm_num]
    exact Detour.row_moment C.grid hc _ _ _
  simp only [tally,Curve.both,mul_add (80:ℝ)]
  refine (h.exp_pair hx hy ha ha).trans ?_
  rw [exp_add 1,← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1]) (exp_pos _).le

theorem fixed_moment (U : Finset (Node n)) (z : Pair.Code U) (A : Finset (Fin m)) :
    j.survey E (fun p ↦ exp (40*C.fixed U z (j.loadAt g p) A)) ≤
      exp (3+2*g.momentCost τ*(A.card+((mask m U).card:ℝ)+4)) := by
  have ht := g.momentCost_ge τ
  have hh (r : Rides n m) (B : Finset (Fin m)) :
      j.survey E (fun p ↦ exp (2*(40*C.tally r (j.loadAt g p) B))) ≤
        exp (1+2*g.momentCost τ*(B.card+2)) := by
    simp only [← mul_assoc (2:ℝ) 40,show (2:ℝ)*40=80 by norm_num]
    exact C.tally_moment h hc _ _
  have he := h.exp_pair (hh C.still A) (hh (C.decode U z) (mask m U)) (by positivity)
    (by positivity)
  simp only [fixed,mul_add (40:ℝ)]
  refine he.trans ?_
  exact (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by
    linarith only [add_one_le_exp 1]) (exp_pos _).le).trans_eq (by rw [← exp_add]; congr 1; ring)

end Corridor

end CoulombBEC
