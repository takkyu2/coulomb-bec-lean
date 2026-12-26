module

public import CoulombBEC.TransferRates

/-!
# The principal term and two capped error transfers, before averaging the choices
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

def double (E : ℝ) (Y : j.Point) (p q : Move b.N j.Vertex) :=
  j.flux E Y (fun x ↦ P.term E Y p x * Q.term E Y q x)

def principal (E : ℝ) (Y : j.Point) (p q : Move b.N j.Vertex) :=
  P.fee Y p * Q.fee Y q *
    j.flux E (change (change Y p) q) (j.leading p.1 q.1)

def bill (E : ℝ) (same : Prop) (Y : j.Point) :=
  j.transported E ((P.pair Q).overrun same) Y

def normal (E : ℝ) (Y : j.Point) (p q : Move b.N j.Vertex) :=
  P.cap Y p * Q.cap (change Y p) q * P.bill Q E False (change (change Y p) q)

def common (E : ℝ) (Y : j.Point) (p q : Move b.N j.Vertex) :=
  P.cap Y p * Q.reserve P (change Y p) q * P.bill Q E True (change (change Y p) q)

def repeatFee := flag (P.lane.exitCell = Q.lane.exitCell) * K * g.inverse b

def repaid (E : ℝ) (Y : j.Point) (p q : Move b.N j.Vertex) :=
  flag (p.1 = q.1) * (P.repeatFee Q * ∑ i, P.common Q E Y p (i,q.2))

omit [NeZero m] in
theorem repeat_nn (hk : 0 ≤ K) : 0 ≤ P.repeatFee Q :=
  mul_nonneg (mul_nonneg (flag_nn _) hk) (g.inverse_pos b).le

variable (h : j.Usable E g K n)
include h

omit [NeZero m] in
theorem principal_nn (Y : j.Point) (p q : Move b.N j.Vertex) :
    0 ≤ P.principal Q E Y p q := mul_nonneg (mul_nonneg (P.fee_nn ..) (Q.fee_nn ..))
      (flux_nn h.valid h.time _ (j.leading_nn _ _))

theorem bill_nn (same : Prop) (Y : j.Point) :
    0 ≤ P.bill Q E same Y := flux_nn h.valid h.time _
      (fun _ ↦ (P.pair Q).overrun_nn _ h.time _)

theorem normal_nn (Y : j.Point) (p q : Move b.N j.Vertex) :
    0 ≤ P.normal Q E Y p q := mul_nonneg
  (mul_nonneg ((P.cap_norm h).nn _ _) ((Q.cap_norm h).nn _ _)) (P.bill_nn Q h ..)

theorem common_nn (Y : j.Point) (p q : Move b.N j.Vertex) :
    0 ≤ P.common Q E Y p q := mul_nonneg
  (mul_nonneg ((P.cap_norm h).nn _ _) ((Q.reserve_norm P h).nn _ _)) (P.bill_nn Q h ..)

theorem repaid_nn (Y : j.Point) (p q : Move b.N j.Vertex) :
    0 ≤ P.repaid Q E Y p q := mul_nonneg (flag_nn _) (mul_nonneg (P.repeat_nn Q h.pos)
      (sum_nonneg fun _ _ ↦ P.common_nn Q h ..))

end Transit

end PathGrid

end CoulombBEC
