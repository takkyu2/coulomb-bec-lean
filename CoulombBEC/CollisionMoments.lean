module

public import CoulombBEC.NearMoments

/-!
# Keeping the full inverse density in the no-collision error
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

def impactAllowance (g : Gate) (τ : ℝ) (U : Finset (Node n)) (H : Finset (Fin m)) :=
  g.tariffRate τ * (1+Roof.weight U+H.card)

omit [NeZero n] in
theorem impactAllowance_nn (g : Gate) (τ : ℝ) (U : Finset (Node n)) (H : Finset (Fin m)) :
    0 ≤ impactAllowance g τ U H := by
  have := g.tariffRate_ge τ
  unfold impactAllowance
  positivity

include h hc hu

theorem heavy_moment [NeZero m] (z : Pair.Code U) (H : Finset (Fin m)) :
    j.survey E (fun p ↦ exp (4*C.heavyFee U z H p)) ≤ exp (impactAllowance g τ U H) := by
  let A := insert (Seats.finalSlot m) (Seats.enlarged H)
  have ha : (A.card:ℝ) ≤ 2*(H.card:ℝ)+1 := by
    exact_mod_cast (show A.card ≤ 2*H.card+1 from (card_insert_le ..).trans
      (Nat.succ_le_succ (Seats.enlarged_card H)))
  have hm : ((mask m U).card:ℝ) ≤ 5*(Roof.weight U:ℝ) := by exact_mod_cast C.mask_size hu
  simp only [heavyFee,← mul_assoc (4:ℝ) 10,show (4:ℝ)*10=40 by norm_num]
  refine (C.fixed_moment h hc U z A).trans (exp_le_exp.mpr ?_)
  have ht := g.momentCost_ge τ
  rw [impactAllowance,Gate.tariffRate]
  linarith only [ht,mul_le_mul_of_nonneg_left (add_le_add ha hm) (zero_le_one.trans ht),
    mul_nonneg (zero_le_one.trans ht) (Nat.cast_nonneg (α:=ℝ) H.card),
    mul_nonneg (zero_le_one.trans ht) (Nat.cast_nonneg (α:=ℝ) (Roof.weight U))]

theorem basic_error {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (z : Pair.Code U) :
    j.survey E (fun p ↦ exp (v*C.basic U z p)-1) ≤
      3*v*(g.tariffRate τ * C.scale U) * exp (v*(g.tariffRate τ * C.scale U)) := by
  have ht := g.tariffRate_ge τ
  by_cases hs : 1 ≤ C.scale U
  · simpa only [one_mul] using h.small hv hv' (one_le_mul_of_one_le_of_one_le ht hs)
      (C.basic_large h hc hu z hs zero_le_one one_le_two)
  simp only [basic,flag_no hs,zero_mul,add_zero]
  rw [PathGrid.survey_const]
  have hr := C.scale_nn U
  have he : exp (v*C.scale U)-1 ≤ v*C.scale U*exp (v*C.scale U) := by
    have hh := exp_affine_lower 0 (v*C.scale U)
    rw [exp_zero] at hh
    linarith only [hh]
  have hh := mul_le_mul_of_nonneg_left hr hv
  have hl := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr ht) hv
  refine (mul_le_mul_of_nonneg_left h.mass (sub_nonneg.mpr
    (one_le_exp_iff.mpr (mul_nonneg hv hr)))).trans ?_
  rw [mul_comm _ (2:ℝ)]
  refine (mul_le_mul_of_nonneg_left he zero_le_two).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul _ (exp_le_exp.mpr hl) (exp_pos _).le (by positivity)
  linarith only [hh,hl]

end Corridor

end CoulombBEC
