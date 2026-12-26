module

public import CoulombBEC.AmbientJumps

/-!
# Uniform ambient loss including the core defect at contact
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

open Curve

variable {b : Box} {τ D T : ℝ} {m : ℕ} {P Q : Curve b D m}
  {s t : Finset (Fin b.N)} {j : PathGrid b τ} {o u : j.Point}

variable {I S U : Finset (Fin b.N)} {L : ℝ} {C : Fin b.N → ℝ}

def ambientCost (T L : ℝ) :=
  (pairPrice T + 4*diffPrice T)*(L+2) + 8*sourcePrice + degreeCost T L * defectHeight

theorem ambientCost_pos (ht : 0 < T) (hl : 0 ≤ L) : 0 < ambientCost T L := by
  have := degreeCost_nn T hl
  have := sourcePrice_pos
  have := defectHeight_pos
  have := pairPrice_pos ht
  have := diffPrice_pos ht
  unfold ambientCost
  positivity

namespace AmbientRows

variable (h : j.AmbientRows I o u L)

include h

theorem both (x y : j.Vertex) :
    (∑ k ∈ I, j.doublePrice x (o k) y (u k)) ≤ 8*sourcePrice := by
  have hp := sourcePrice_pos
  have hh (a : Site) : sourcePrice * monoWeight b.side a ≤ sourcePrice := by
    apply mul_le_of_le_one_right hp.le
    simpa only [monoWeight,decay,pow_one] using decay.le_one 1 (radius_nn b.side_pos a)
  have he (k) (_ : k ∈ I) :
      j.doublePrice x (o k) y (u k) ≤ flag (o k ≠ u k) * (4*sourcePrice) := by
    unfold doublePrice
    refine mul_le_mul_of_nonneg_left ?_ (flag_nn _) |>.trans
      (mul_le_mul_of_nonneg_right (flag_mono fun h ↦ h.2) (by positivity))
    linarith only [hh (j.gap x (o k)),hh (j.gap x (u k)),hh (j.gap (o k) y),hh (j.gap y (u k))]
  have hu := sum_le_sum he
  rw [← sum_mul] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right h.changes hp.le]

theorem edge (ht : 0 < T) (x y : j.Vertex) :
    (∑ k ∈ I, j.edgeFloor T x (o k) y (u k)) ≤ ambientCost T L := by
  have hn (k) (_ : k ∈ I) : neutralWeight b.side (j.gap x (o k)) ≤
      rayWeight b.side (j.gap x (o k)) :=
    decay.power (radius_nn b.side_pos _) (by decide : 2 ≤ 3)
  have hp := mul_le_mul_of_nonneg_left ((sum_le_sum hn).trans (h.rays (.inl rfl) x))
    (pairPrice_pos ht).le
  have hq := mul_le_mul_of_nonneg_right (h.degree ht x) defectHeight_pos.le
  unfold ambientCost
  simp only [edgeFloor,edgePrice,sum_add_distrib,← sum_mul,← mul_sum]
  linarith only [hp,hq,h.both x y,h.jumpIn ht x y,h.jumpOut ht x]

end AmbientRows

end PathGrid

end CoulombBEC
