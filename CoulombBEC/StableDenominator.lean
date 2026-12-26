module

public import CoulombBEC.ForcedChoices

/-!
# Changing two tracks costs a factor only at the affected levels
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ v : ℝ} {j : PathGrid b τ} {x y : j.Tracks}
    {m : ℕ} {I : Finset (Fin b.N)} {w a : Fin b.N}

theorem supply_lower (ha : a ∈ I) (hx : j.activeTrack 1 (x a)) :
    1 ≤ j.supply I x := by
  rw [← flag_yes hx]
  exact single_le_sum (f:=fun i ↦ j.retained (x i)) (fun _ _ ↦ flag_nn _) ha

theorem coupon_cover (hv : 0 < v) (ha : a ∈ I)
    (P Q E : Prop) [Decidable P] [Decidable Q] [Decidable E]
    (hs : 1 ≤ v * j.supply I y)
    (hc : j.supply I x ≤ j.supply I y + if E then 2 else 0)
    (hf : P → a = w) (ht : ¬ P → ¬ Q → j.activeTrack 1 (x a)) :
    (j.supply I y)⁻¹ ≤ (if E then 1+2*v else 1) * j.coupon I x v P Q w a := by
  have hy := pos_of_mul_pos_right (zero_lt_one.trans_le hs) hv.le
  have hu := (inv_le_iff_one_le_mul₀ hy).mpr hs
  have hg : (j.supply I y)⁻¹ ≤ (if E then 1+2*v else 1) * v := by
    refine hu.trans (le_mul_of_one_le_left hv.le ?_)
    split <;> linarith
  unfold coupon
  by_cases hp : P
  · rw [ite_eq_left hp,ite_eq_left (hf hp)]
    exact hg
  rw [ite_eq_right hp]
  by_cases hq : Q
  · rw [ite_eq_left hq]
    exact hg
  have he := ht hp hq
  have hx := zero_lt_one.trans_le (supply_lower ha he)
  rw [ite_eq_right hq,ballot,show j.retained (x a) = 1 from flag_yes he,← mul_div_assoc,
    mul_one,← one_div,div_le_div_iff₀ hy hx,one_mul]
  split_ifs at hc ⊢ <;> nlinarith only [hc,hs]

structure Discount (j : PathGrid b τ) (v : ℝ) (R : Seats (Fin b.N) m)
    (F H E : Finset (Fin m)) (w : Fin m → Fin b.N) (y x : j.Tracks) (r : R.Pick) : Prop where
  funded : ∀ i, 1 ≤ v * j.supply (R.pool i) y
  change : ∀ i, j.supply (R.pool i) x ≤ j.supply (R.pool i) y + if i ∈ E then 2 else 0
  force : ∀ i ∈ F, R.take r i = w i
  retain : ∀ i ∉ F, i ∉ H → j.activeTrack 1 (x (R.take r i))

variable {R : Seats (Fin b.N) m} {F H E : Finset (Fin m)} {g : Fin m → Fin b.N}
    {r : R.Pick} {W : j.Tracks → ℝ}

theorem Discount.bound (h : j.Discount v R F H E g y x r) (hv : 0 < v) (hw : W y ≤ 1) :
    j.payment R W y ≤ (1+2*v)^E.card * j.ticket v R F H g x r := by
  have he (i : Fin m) (_ : i ∈ univ) := coupon_cover hv (R.belongs r i)
    (i ∈ F) (i ∈ H) (i ∈ E) (h.funded i) (h.change i) (h.force i) (h.retain i)
  have hh := prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr (j.supply_nn (R.pool i) y)) he
  rw [prod_mul_distrib,prod_ite_mem,univ_inter,prod_const] at hh
  exact (mul_le_of_le_one_left (prod_nonneg (fun _ _ ↦ inv_nonneg.mpr (j.supply_nn ..)))
    hw).trans hh

end PathGrid

end CoulombBEC
