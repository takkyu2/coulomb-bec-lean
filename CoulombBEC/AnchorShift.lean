module

public import CoulombBEC.OverlapMass
public import CoulombBEC.ProbeBudget

/-!
# Recentering a one-body bridge is an exact scalar change of law
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ B T A M : ℝ} {j : PathGrid b τ}
    {I : Finset (Fin b.N)} {i : Fin b.N} {r : j.Path} {y : j.Point}
    {o a : j.Vertex} {z w : Site}

def carried (j : PathGrid b τ) (I : Finset (Fin b.N)) (i : Fin b.N)
    (B : ℝ) (r : j.Path) (y : j.Point) (a o : j.Vertex) (z : Site) :=
  j.tubeLaw B (o-a) (j.passengerField I i r y o z)

def anchorBill (j : PathGrid b τ) (I : Finset (Fin b.N)) (i : Fin b.N)
    (r : j.Path) (y : j.Point) (z : Site) :=
  ∑ k, j.s * j.anchor I i (j.mid r k) y z

theorem carried_shift (j : PathGrid b τ) (I : Finset (Fin b.N)) (i : Fin b.N)
    (B : ℝ) (r : j.Path) (y : j.Point) (a o : j.Vertex) (z w : Site) :
    j.carried I i B r y a o z = fun x ↦
      exp (j.anchorBill I i r y z - j.anchorBill I i r y w) * j.carried I i B r y a o w x := by
  funext x
  have he : -j.fieldBill (j.passengerField I i r y o z) x =
      (j.anchorBill I i r y z - j.anchorBill I i r y w) +
        -j.fieldBill (j.passengerField I i r y o w) x := by
    simp only [fieldBill,anchorBill,passengerField,exterior,mul_sub,sum_sub_distrib]
    ring
  rw [carried,tubeLaw,he,exp_add,carried,tubeLaw,mul_left_comm]

theorem Fine.carried_credit (h : j.Fine M) (hl : 1 < b.side/2)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (hb : 1 ≤ B) (hw : B/8 ≤ T)
    (hy : j.within (B/128) o a) (hf : j.Budget B (j.passengerField I i r y o w) A)
    (hv : tiltPrice B τ A ≤ M) (z : Site) :
    j.Credit T (j.carried I i B r y a o z) (opponentCost B τ (tiltPrice B τ A)) := by
  rw [carried_shift _ _ _ _ _ _ _ _ _ w]
  exact (h.credit hl hτ ht hu hb hw hy hf hv).mult (exp_pos _).le

theorem Fine.carried_price (h : j.Fine M) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (hb : 1 ≤ B)
    (hy : j.within (B/128) o a) (hf : j.Budget B (j.passengerField I i r y o w) A)
    (z : Site) :
    RatioBand (𝔼 x, j.carried I i B r y a o z x)
      (exp (j.anchorBill I i r y z - j.anchorBill I i r y w) * b.volume) (logPrice B τ A) := by
  have hp := div_pos (h.positive_mass hl hτ ht hu hb hy hf) b.vol_pos
  have he := h.log_mass hl hτ ht hu hb hy hf
  rw [abs_le,le_log_iff_exp_le hp,log_le_iff_le_exp hp,
    le_div_iff₀ b.vol_pos,div_le_iff₀ b.vol_pos] at he
  rw [carried_shift _ _ _ _ _ _ _ _ _ w,← mul_expect]
  refine ⟨mul_nonneg (exp_pos _).le b.vol_pos.le,?_,?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he.1 (exp_pos _).le
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he.2 (exp_pos _).le

end PathGrid

end CoulombBEC
