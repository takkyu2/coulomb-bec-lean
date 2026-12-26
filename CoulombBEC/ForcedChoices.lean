module

public import CoulombBEC.ChoiceNormalization

/-!
# Subprobability weights for internal choices and the extra inverse density for each prescribed label
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ v K : ℝ} {j : PathGrid b τ} {x : j.Tracks}
    {m : ℕ} {I : Finset (Fin b.N)}

def ballot (j : PathGrid b τ) (I : Finset (Fin b.N)) (x : j.Tracks) (a : Fin b.N) :=
  j.retained (x a) / j.supply I x

theorem ballot_nn (j : PathGrid b τ) (I : Finset (Fin b.N)) (x : j.Tracks) (a : Fin b.N) :
    0 ≤ j.ballot I x a := div_nonneg (flag_nn _) (j.supply_nn ..)

theorem ballot_sum (j : PathGrid b τ) (I : Finset (Fin b.N)) (x : j.Tracks) :
    (∑ a ∈ I, j.ballot I x a) ≤ 1 := by
  simp only [ballot,← sum_div]
  exact div_self_le_one _

def coupon (j : PathGrid b τ) (I : Finset (Fin b.N)) (x : j.Tracks) (v : ℝ)
    (P Q : Prop) [Decidable P] [Decidable Q] (w a : Fin b.N) :=
  if P then (if a = w then v else 0) else if Q then v else j.ballot I x a

theorem coupon_nn (hv : 0 ≤ v) (I : Finset (Fin b.N)) (x : j.Tracks)
    (P Q : Prop) [Decidable P] [Decidable Q] (w a : Fin b.N) :
    0 ≤ j.coupon I x v P Q w a := by
  unfold coupon
  split_ifs <;> first | exact hv | exact le_rfl | exact j.ballot_nn ..

theorem coupon_sum (hv : 0 ≤ v) (hk : 1 ≤ K) (hc : I.card * v ≤ K) (x : j.Tracks)
    (P Q : Prop) [Decidable P] [Decidable Q] (w : Fin b.N) :
    (∑ a : ↥I, j.coupon I x v P Q w a) ≤
      (if P then v else 1) * (if Q then K else 1) := by
  rw [show (∑ a : ↥I, j.coupon I x v P Q w a) = ∑ a ∈ I, j.coupon I x v P Q w a from
    sum_attach I _]
  by_cases hp : P
  · simp only [coupon,ite_eq_left hp,sum_ite_eq']
    have hq : 1 ≤ if Q then K else 1 := by split <;> first | exact hk | exact le_rfl
    exact le_trans (show (if w ∈ I then v else 0) ≤ v by split <;> first | rfl | exact hv)
      (le_mul_of_one_le_right hv hq)
  simp only [coupon,ite_eq_right hp,one_mul]
  by_cases hq : Q
  · simpa only [ite_eq_left hq,sum_const,nsmul_eq_mul] using hc
  simp only [ite_eq_right hq]
  exact j.ballot_sum ..

variable (R : Seats (Fin b.N) m) (F H : Finset (Fin m)) (w : Fin m → Fin b.N)

def ticket (j : PathGrid b τ) (v : ℝ) (R : Seats (Fin b.N) m) (F H : Finset (Fin m))
    (w : Fin m → Fin b.N) (x : j.Tracks) (r : R.Pick) :=
  ∏ i, j.coupon (R.pool i) x v (i ∈ F) (i ∈ H) (w i) (R.take r i)

theorem ticket_nn (hv : 0 ≤ v) (x : j.Tracks) (r : R.Pick) :
    0 ≤ j.ticket v R F H w x r := prod_nonneg fun _ _ ↦ coupon_nn hv ..

theorem ticket_sum (hv : 0 ≤ v) (hk : 1 ≤ K) (hc : ∀ i, (R.pool i).card * v ≤ K) (x : j.Tracks) :
    (∑ r : R.Pick, j.ticket v R F H w x r) ≤ v^F.card * K^H.card := by
  let f (i : Fin m) (a : ↥(R.pool i)) :=
    j.coupon (R.pool i) x v (i ∈ F) (i ∈ H) (w i) a
  have he : (∑ r : R.Pick, j.ticket v R F H w x r) = ∏ i, ∑ a, f i a :=
    (Fintype.prod_sum f).symm
  rw [he]
  refine le_trans (prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ coupon_nn hv ..)
    (fun i _ ↦ coupon_sum hv hk (hc i) x (i ∈ F) (i ∈ H) (w i))) ?_
  simp only [prod_mul_distrib,prod_ite_mem,univ_inter,prod_const,le_refl]

end PathGrid

end CoulombBEC
