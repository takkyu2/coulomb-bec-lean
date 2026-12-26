module

public import CoulombBEC.CollisionMoments

/-!
# An exponential gain on nonempty records and the full inverse-density gain on the clean term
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

variable [NeZero m]

theorem residue_le (hτ : 0 < τ) (same : Prop) (z : Pair.Code U) (H : Finset (Fin m))
    (p : j.Path) : C.residue same U z H p ≤ exp (C.bulkFee U z p + C.heavyFee U z H p) := by
  rw [residue]
  split
  · exact (sub_le_self _ (flag_nn _)).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (C.heavyFee_nn hτ U z H p)))
  exact le_rfl

def saving (g : Gate) (b : Box) (U : Finset (Node n)) :=
  (g.rate*b.density-5)/4*Roof.weight U - 1

omit [NeZero m] in
include h hu in
theorem saving_bound (hr : (C.watch j).Rare E.orig (g.rate*b.density)) (hp : Packed U) :
    j.event E ((C.watch j).noted U) ≤ exp (-(2*saving g b U)) := by
  rcases U.eq_empty_or_nonempty with he|hn
  · rw [he,saving,Roof.weight,sum_empty,Nat.cast_zero,mul_zero]
    have hh := h.mono (X:=fun p ↦ flag ((C.watch j).noted ∅ p)) (Y:=fun _ ↦ 1)
      fun p ↦ flag_le _
    exact hh.trans (h.mass.trans ((show (2:ℝ) ≤ exp 1 by linarith only [add_one_le_exp 1]).trans
      (exp_le_exp.mpr (by norm_num))))
  refine (h.fewer (hr.trace h.valid h.pos hp hn hu)).trans (exp_le_exp.mpr ?_)
  unfold saving
  linarith

include h hc hu

theorem marked_exp (hr : (C.watch j).Rare E.orig (g.rate*b.density))
    (hp : Packed U) (hd : 2*g.costRate ≤ b.density) (same : Prop) (z : Pair.Code U)
    (H : Finset (Fin m)) :
    j.survey E (fun p ↦ flag ((C.watch j).noted U p) * C.residue same U z H p) ≤
      6*exp (-saving g b U+(2*(g.costRate/b.density)*C.allowance τ U +
        impactAllowance g τ U H)) := by
  have hv := (div_pos g.costRate_pos b.density_pos).le
  have hv' : 2*(g.costRate/b.density) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one b.density_pos]
    exact hd
  refine le_trans (h.mono fun p ↦ mul_le_mul_of_nonneg_left
    (C.residue_le h.pos same z H p) (flag_nn _)) ?_
  exact h.full_rare hv hv' (zero_le_one.trans (C.allowance_ge τ U))
    (impactAllowance_nn ..) (C.basic_moment h hc hu z) (C.heavy_moment h hc hu z H)
    (C.saving_bound h hu hr hp)

end Corridor

end CoulombBEC
