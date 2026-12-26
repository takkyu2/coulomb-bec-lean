module

public import CoulombBEC.FullAnchor

/-!
# Bounds on a bridge mass with the exact common spatial constant kept outside
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

theorem RatioBand.four {P Q D Z a b c d v m n r s : ℝ}
    (hp : RatioBand P (exp a * v) m)
    (hq : RatioBand Q (exp b * v) n)
    (hd : RatioBand D (exp c * v) r)
    (hz : RatioBand Z (exp d * v) s) :
    P * Q ≤ exp ((m+n)+(r+s) + (a+b-(c+d))) * (D * Z) := by
  have he : exp a * v * (exp b * v) =
      exp (a+b-(c+d)) * (exp c * v * (exp d * v)) := by
    rw [mul_mul_mul_comm (exp a),mul_mul_mul_comm (exp c),← exp_add,← exp_add,← mul_assoc (exp (a+b-(c+d))),
      ← exp_add,sub_add_cancel]
  have hu := (hp.mul hq).upper
  rw [he] at hu
  refine hu.trans ?_
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd.mul hz).symm.upper
    (exp_pos (a+b-(c+d))).le) (exp_pos (m+n)).le
  refine hh.trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add,add_right_comm (m+n)]

namespace PathGrid

variable {b : Box} {τ B A M : ℝ} {j : PathGrid b τ}
    {I : Finset (Fin b.N)} {i : Fin b.N} {r : j.Path} {y : j.Point}
    {o a : j.Vertex} {w : Site}

def displacement (j : PathGrid b τ) (I : Finset (Fin b.N)) (r : j.Path)
    (y : j.Point) (z w : Site) := j.fullBill I r y z - j.fullBill I r y w

theorem Fine.local_mass (h : j.Fine M) (hl : 1 < b.side/2) (hd : 1 ≤ b.density)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (hb : 1 ≤ B)
    (hi : i ∈ I) (hy : j.within (B/128) o a) (hf : j.Budget B (j.passengerField I i r y o w) A)
    (z : Site) :
    RatioBand (𝔼 x, j.carried I i B r y a o z x)
      (exp (j.displacement I r y z w) * b.volume) (logPrice B τ A + selfPrice) := by
  refine (h.carried_price (by linarith) hτ ht hu hb hy hf z).trans
    (RatioBand.shift b.vol_pos.le ?_)
  have he (x : Site) := abs_le.mp ((j.fullBill_error hi hl hτ ht r y x).trans
    (div_le_div_of_nonneg_left selfPrice_pos.le zero_lt_two
      (show 2 ≤ 2*b.density by linarith)))
  rw [abs_le,displacement]
  constructor <;> linarith only [(he z).1,(he w).1,(he z).2,(he w).2]

end PathGrid

end CoulombBEC
