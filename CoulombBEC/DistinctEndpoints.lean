module

public import CoulombBEC.EndpointQuote

/-!
# No loss in the principal coefficient when the two tags differ
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

namespace Transit

open Turn

variable {g : Gate} {K : ℝ} {n m : ℕ} [NeZero n] {Y : j.Point}
    {p q : Move b.N j.Vertex} {x : j.Tracks} (P Q : j.Transit g K n m)

variable [NeZero m]

variable (h : j.Usable E g K n)

include h

theorem distinct (hs : P.squareActive Q E Y p q) (he : p.1 ≠ q.1) :
    P.double Q E Y p q ≤ P.principal Q E Y p q + P.normal Q E Y p q := by
  obtain ⟨⟨x,hp⟩,y,hq⟩ := hs
  have hb := P.quote_bound Q h (P.cluster hp) (Q.cluster hq)
  rw [ite_eq_right he,sum_singleton,ite_eq_right he,one_mul,Prod.mk.eta,
    show (p.1 = q.1) = False by simp [he],mul_add] at hb
  rw [normal,P.cap_copy Q h (P.enabled hp) (Q.enabled hq) he]
  exact hb

theorem common_payment (hp : P.ready Y) (hq : Q.ready Y)
    (ha : P.fee Y p ≠ 0) (hb : Q.fee Y q ≠ 0) (he : p.1 = q.1)
    (i : Fin b.N) (hi : i ∈ j.binAt Y g.radius P.stop) :
    P.fee Y p * Q.fee Y q * (g.inverse b *
      P.bill Q E True (change (change Y p) (i,q.2))) ≤
        P.repeatFee Q * P.common Q E Y p (i,q.2) := by
  rw [repeatFee,flag_yes (P.agree Q ha hb he),one_mul,common]
  have hh := P.enter Q h hp hq ha i hi q.2
  rw [he,Prod.mk.eta] at hh
  refine (mul_le_mul_of_nonneg_right hh
    (mul_nonneg (g.inverse_pos b).le (P.bill_nn Q h ..))).trans_eq ?_
  ring

end Transit

end PathGrid

end CoulombBEC
