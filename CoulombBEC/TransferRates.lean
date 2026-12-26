module

public import CoulombBEC.TransferEnabled
public import CoulombBEC.CoarseLevel

/-!
# The capped kernels coincide with the original rates on active crossings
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

variable (h : j.Usable E g K n)

include h

theorem cap_norm : Controlled P.cap (ceiling g K) := P.input.norm h.pos P.output

theorem reserve_norm : Controlled (P.reserve Q) (ceiling g K) :=
  P.input.norm h.pos (h.last Q.stop)

theorem reserve_next (hp : P.ready Y) (hq : Q.ready Y)
    (hne : p.1 ≠ q.1) : P.reserve Q (change Y p) q = P.spare Q Y q := by
  rw [reserve,limited,flag_yes ((h.last Q.stop).next h.density h.pos hq.2.2 p),
    flag_yes (P.input.pair h.density h.pos hp.1 p q),one_mul,mul_one,Turn.toll,fixed hne.symm]
  rfl

theorem cap_copy (hp : P.ready Y) (hq : Q.ready Y) (hne : p.1 ≠ q.1) :
    P.cap Y p * Q.cap (change Y p) q = P.fee Y p * Q.fee Y q := by
  rw [P.cap_start h.density h.pos hp,Q.cap_next h.density h.pos hq hne]

theorem spare_copy (hp : P.ready Y) (hq : Q.ready Y) (hne : p.1 ≠ q.1)
    (he : q.1 ∈ j.binAt Y g.radius P.stop) :
    P.cap Y p * Q.reserve P (change Y p) q = P.fee Y p * (b.volume * Q.start q.2) := by
  rw [P.cap_start h.density h.pos hp,Q.reserve_next P h hq hp hne,
    spare,Turn.toll,coverWeight_at,flag_yes he,mul_one]

theorem enter (hp : P.ready Y) (hq : Q.ready Y)
    (ha : P.fee Y p ≠ 0) (i : Fin b.N)
    (hi : i ∈ j.binAt Y g.radius P.stop) (v : j.Vertex) :
    P.fee Y p * Q.fee Y (p.1,v) ≤
      K * (P.cap Y p * Q.reserve P (change Y p) (i,v)) := by
  have hne : p.1 ≠ i := by
    intro he
    subst i
    have he : P.lane.lifted m 0 = P.lane.exitCell := P.grid.same hi (P.target ha)
    have hh : (m:ZMod n) = ((m+1:ℕ):ZMod n) := congrFun he 0
    have := Lane.cast_distinct (Nat.le_of_succ_le P.lane.size) P.lane.size hh
    omega
  rw [P.spare_copy Q h hp hq hne hi]
  rw [show Q.fee Y (p.1,v) = Q.finish (Y p.1)*Q.start v from rfl]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Q.output.peak _)
    (Q.input.nn v)) (P.fee_nn _ _)).trans_eq (by ring)

end Transit

end PathGrid

end CoulombBEC
