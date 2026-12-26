module

public import CoulombBEC.TransferBilinear

/-!
# Eliminating the terminal wave through the two truncated replacement operators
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

def measured (E : ℝ) :=
  ∀ same : Prop, rms (P.bill Q E same) ≤ 2*(P.pair Q).residual τ same

theorem bill_bound (h : j.Usable E g K n) (hm : P.measured Q E) :
    (𝔼 Y, j.arrival E Y * P.surplus Q E Y) ≤
      4*(ceiling g K)^2 * ((P.pair Q).residual τ False + P.repeatFee Q *
        (P.pair Q).residual τ True) := by
  have hs := (P.cap_norm h).twice h.ceiled (Q.cap_norm h) h.arrival (hm False)
  have ht := (P.cap_norm h).twice h.ceiled (Q.reserve_norm P h) h.arrival (hm True)
  simp only [surplus,mul_add,mul_left_comm _ (P.repeatFee Q),expect_add_distrib,← mul_expect]
  exact (add_le_add hs (mul_le_mul_of_nonneg_left ht (P.repeat_nn Q h.pos))).trans_eq (by ring)

omit [NeZero m] in
theorem repeat_bound (h : j.Usable E g K n) :
    P.repeatFee Q * (P.pair Q).residual τ True ≤
      K * g.inverse b * (g.prefactor τ * (1+3*g.growth τ) * (P.pair Q).amplifier τ) := by
  by_cases he : P.lane.exitCell = Q.lane.exitCell
  · rw [repeatFee,flag_yes he,one_mul]
    exact mul_le_mul_of_nonneg_left ((P.pair Q).shared_le τ h.density he)
      (mul_nonneg h.pos (g.inverse_pos b).le)
  rw [repeatFee,flag_no he,zero_mul,zero_mul,zero_mul]
  have := h.pos
  have := g.inverse_pos b
  have := Corridor.pref_pos g τ
  have := g.growth_pos τ
  have := (P.pair Q).amp_pos τ
  positivity

def cost (g : Gate) (K τ : ℝ) :=
  4*(ceiling g K)^2 * g.prefactor τ *
    (3*g.growth τ + K/(g.count/2)*(1+3*g.growth τ))

theorem cost_nn (g : Gate) (h : 0 ≤ K) (τ : ℝ) : 0 ≤ cost g K τ := by
  have := g.growth_pos τ
  have := g.count_pos
  have := Corridor.pref_pos g τ
  unfold cost
  positivity

theorem terminal_cost (h : j.Usable E g K n) (hm : P.measured Q E) :
    (𝔼 Y, j.arrival E Y * P.surplus Q E Y) ≤
      cost g K τ / b.density * (P.pair Q).amplifier τ := by
  apply (P.bill_bound Q h hm).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl (P.repeat_bound Q h))
    (show 0 ≤ 4*(ceiling g K)^2 by positivity)).trans_eq
  rw [Corridor.ordinary_eq,cost,Gate.inverse,Gate.minimum,mul_inv_rev]
  ring

end Transit

end PathGrid

end CoulombBEC
