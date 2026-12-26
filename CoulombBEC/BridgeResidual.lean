module

public import CoulombBEC.TubeFloor

/-!
# A moving Coulomb singularity in the interacting, confined one-particle law
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ A B M : ℝ} {j : PathGrid b τ}
  {F : j.Background} {y : j.Vertex}

def tiltPrice (B τ A : ℝ) := A + tubePrice B τ A

theorem PathGrid.Fine.positive_mass (h : j.Fine M) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (hb : 1 ≤ B)
    (hy : siteRadius b.side (meshSite y) ≤ B/128) (hf : j.Budget B F A) :
    0 < j.tubePartition B y F :=
  lt_of_lt_of_le (mul_pos (exp_pos _) (h.walk_pos hτ _)) (h.partition_low hl hτ ht hu hb hy hf)

theorem PathGrid.Fine.tilt_density (h : j.Fine M) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (hb : 1 ≤ B)
    (hy : siteRadius b.side (meshSite y) ≤ B/128) (hf : j.Budget B F A) (x : j.Track) :
    j.walk y / j.tubePartition B y F * j.tubeLaw B y F x ≤
      exp (tiltPrice B τ A) * j.pin y x := by
  have hp := h.positive_mass hl hτ ht hu hb hy hf
  have hh := h.partition_low hl hτ ht hu hb hy hf
  rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at hh
  have hv : j.walk y / j.tubePartition B y F ≤ exp (tubePrice B τ A) :=
    (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact hh)
  rw [tiltPrice,add_comm,exp_add,mul_assoc]
  exact mul_le_mul hv (hf.tube_cap hτ ht (zero_lt_one.trans_le hb) y x)
    (j.tubeLaw_nn hτ ..) (exp_pos _).le

theorem PathGrid.Fine.tilt_green (h : j.Fine M) (hl : 1 < b.side/2)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (hb : 1 ≤ B)
    (hy : siteRadius b.side (meshSite y) ≤ B/128) (hf : j.Budget B F A)
    (hv : tiltPrice B τ A ≤ M) (z : Fin j.n → j.Vertex) :
    (𝔼 x, j.tubeLaw B y F x * ∑ i, j.s * |j.rhoGreen (j.tagPosition x i - z i)|) ≤
      opponentCost B τ (tiltPrice B τ A) * j.tubePartition B y F := by
  have hl' : 1 ≤ b.side := by linarith
  have hp := h.positive_mass hl' hτ ht hu hb hy hf
  let c := j.walk y / j.tubePartition B y F
  have hc : 0 < c := div_pos (h.walk_pos hτ _) hp
  have hm : (𝔼 x, c * j.tubeLaw B y F x) = j.walk y := by
    rw [← mul_expect]
    exact div_mul_cancel₀ _ hp.ne'
  have hh := h.moving_green hl hτ ht hy (fun x ↦ mul_nonneg hc.le (j.tubeLaw_nn hτ B y F x))
    hm (h.tilt_density hl' hτ ht hu hb hy hf) hv z
  simp only [mul_assoc c,← mul_expect] at hh
  apply le_of_mul_le_mul_left _ hc
  rw [mul_left_comm c,show c * j.tubePartition B y F = _ from div_mul_cancel₀ (j.walk y) hp.ne']
  exact hh

end CoulombBEC
