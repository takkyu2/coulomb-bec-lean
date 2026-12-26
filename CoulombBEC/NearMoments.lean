module

public import CoulombBEC.FourRows

/-!
# The near-strip exponential moment costs at most a constant times its geometric size
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

def Gate.tariffRate (g : Gate) (τ : ℝ) := 20*g.momentCost τ

theorem Gate.tariffRate_ge (g : Gate) (τ : ℝ) : 1 ≤ g.tariffRate τ := by
  rw [tariffRate]
  linarith only [g.momentCost_ge τ]

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

open Roof

variable {E : j.Tilt} (h : j.Soft E) (hc : j.ProbedCells E g n)
    (hu : ∀ v ∈ U, 0 < v.2)

def allowance (τ : ℝ) (U : Finset (Node n)) := 1+g.tariffRate τ * C.scale U

theorem allowance_ge (τ : ℝ) (U : Finset (Node n)) : 1 ≤ C.allowance τ U :=
  le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (g.tariffRate_ge τ)) (C.scale_nn U))

include h hc hu

theorem basic_large (z : Pair.Code U) (hs : 1 ≤ C.scale U) {a : ℝ}
    (_ha : 0 ≤ a) (ha' : a ≤ 2) :
    j.survey E (fun p ↦ exp (a * C.basic U z p)) ≤ exp (g.tariffRate τ * C.scale U) := by
  let S := C.zone U
  have hb := C.fixed_moment h hc U z S
  have hm : ((mask m U).card:ℝ) ≤ C.scale U :=
    (Nat.cast_le.mpr (card_le_card (show mask m U ⊆ C.zone U from subset_union_right))).trans
      (C.zone_le hu)
  have hh (p : j.Path) : exp (a * C.basic U z p) ≤
      exp (2*C.scale U) * exp (40*C.fixed U z (j.loadAt g p) S) := by
    have hn : 0 ≤ C.fixed U z (j.loadAt g p) S :=
      C.fixed_nn U z (fun v ↦ (PathGrid.loadAt_pos h.pos _ p v).le) S
    rw [← exp_add,exp_le_exp,basic,flag_yes hs,one_mul]
    change a*(C.scale U + C.fixed U z (j.loadAt g p) S) ≤ _
    linarith only [mul_le_mul_of_nonneg_right ha' (add_nonneg (C.scale_nn U) hn),hn]
  have he := h.mono hh
  rw [PathGrid.survey_scale] at he
  refine (he.trans (mul_le_mul_of_nonneg_left hb (exp_pos _).le)).trans ?_
  rw [← exp_add,exp_le_exp,Gate.tariffRate]
  have hk := g.momentCost_ge τ
  have hz : (S.card:ℝ) ≤ C.scale U := C.zone_le hu
  linarith only [hs,mul_le_mul_of_nonneg_left (add_le_add hz hm) (zero_le_one.trans hk),
    mul_le_mul_of_nonneg_left hs (zero_le_one.trans hk),
    mul_le_mul_of_nonneg_right hk (C.scale_nn U)]

theorem basic_moment (z : Pair.Code U) :
    j.survey E (fun p ↦ exp (2*C.basic U z p)) ≤ exp (2*C.allowance τ U) := by
  by_cases hs : 1 ≤ C.scale U
  · refine (C.basic_large h hc hu z hs zero_le_two le_rfl).trans (exp_le_exp.mpr ?_)
    rw [allowance]
    linarith only [mul_nonneg (zero_le_one.trans (g.tariffRate_ge τ)) (C.scale_nn U)]
  simp only [basic,flag_no hs,zero_mul,add_zero]
  rw [PathGrid.survey_const]
  refine (mul_le_mul_of_nonneg_left (h.mass.trans (show (2:ℝ) ≤ exp 1 by
    linarith only [Real.add_one_le_exp 1])) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,allowance]
  linarith only [mul_le_mul_of_nonneg_right (g.tariffRate_ge τ) (C.scale_nn U)]

end Corridor

end CoulombBEC
