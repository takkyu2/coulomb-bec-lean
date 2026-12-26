module

public import CoulombBEC.GridSingular

/-!
# Linear Coulomb control for any moving opponent, without separation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E M U B : ℝ} {j : PathGrid b τ} {y : j.Vertex}

def opponentCost (B τ U : ℝ) := movingPrice B τ 2 U + (1+regularGreenCost 1)

theorem PathGrid.Fine.moving_green (h : j.Fine M) (hl : 1 < b.side/2)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hy : siteRadius b.side (meshSite y) ≤ B/128)
    {q : j.Track → ℝ} (hq : ∀ x, 0 ≤ q x) (hm : (𝔼 x, q x) = j.walk y)
    (hb : ∀ x, q x ≤ exp U * j.pin y x) (hv : U ≤ M) (z : Fin j.n → j.Vertex) :
    (𝔼 x, q x * ∑ i, j.s * |j.rhoGreen (j.tagPosition x i - z i)|) ≤
      opponentCost B τ U * j.walk y := by
  have hc := h.moving_core (by linarith) hτ ht hy hq hm hb hv z
  have he (x : j.Track) : (∑ i, j.s * |j.rhoGreen (j.tagPosition x i - z i)|) ≤
      (∑ i, j.s * j.rhoCore (j.tagPosition x i - z i)) + (1 + regularGreenCost 1) := by
    have hh := sum_le_sum (s:=univ) fun (i : Fin j.n) _ ↦ mul_le_mul_of_nonneg_left
      (cappedGreen_bound hl j.cap (meshSite (j.tagPosition x i - z i))) (j.step_pos hτ).le
    simp only [mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    refine hh.trans (add_le_add le_rfl ?_)
    linarith only [mul_le_of_le_one_left (add_pos zero_lt_one (regularGreenCost_pos 1)).le
      ((j.inner_duration hτ).trans ht)]
  have hh := expect_le_expect (s:=univ) fun x _ ↦ mul_le_mul_of_nonneg_left (he x) (hq x)
  simp only [mul_add,expect_add_distrib,← expect_mul,hm] at hh
  rw [opponentCost,add_mul,mul_comm (1 + regularGreenCost 1)]
  exact hh.trans (add_le_add hc (le_of_eq (by ring)))

end CoulombBEC
