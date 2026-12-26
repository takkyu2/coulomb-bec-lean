module

public import CoulombBEC.TouchingPair

/-!
# Uniform action bounds over the full time mesh, before integration
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T B : ℝ} {j : PathGrid b τ}
    {x y : j.Track} {o p : j.Vertex}

def trapped (j : PathGrid b τ) (T : ℝ) (x : j.Track) :=
  ∀ k, siteRadius b.side (meshSite (j.tagPosition x k)) ≤ T

theorem activeTrack.trapped (h : j.activeTrack B x) (hb : 0 < B) (ht : B/8 ≤ T) :
    j.trapped T x := fun k ↦ (inTube.stay h hb b.side_pos k.castSucc.succ).trans ht

theorem trapped.within (h : j.trapped T x) (o : j.Vertex) (k : Fin j.n) :
    j.within T (o + j.tagPosition x k) o := by
  unfold PathGrid.within gap
  rw [add_sub_cancel_left]
  exact h k

def costPair (j : PathGrid b τ) (o p u v : j.Vertex) (x y : j.Track) :=
  ∑ k, j.s * j.dipole (o + j.tagPosition x k) (p + j.tagPosition y k) u v

def impact (j : PathGrid b τ) (o p : j.Vertex) (x y : j.Track) :=
  ∑ k, j.s * |j.rhoGreen (j.tagPosition x k - (p + j.tagPosition y k - o))|

theorem costPair_swap (j : PathGrid b τ) (o p u v : j.Vertex) (x y : j.Track) :
    j.costPair o p u v x y = j.costPair p o v u y x := by
  refine sum_congr rfl fun k _ ↦ ?_
  exact congrArg (j.s * ·) (j.dipole_symm ..)

theorem dipoleAct_home (j : PathGrid b τ) (o u : j.Point) (x : j.Tracks) (i k : Fin b.N) :
    j.dipoleAct (bringHome o x) u i k =
      j.costPair (o i) (o k) (u i) (u k) (x i) (x k) := by
  simp only [dipoleAct,remainderAt,mid_home,costPair]

theorem trapped.action (hx : j.trapped T x) (hy : j.trapped T y)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 1 < b.side/2)
    (ht : 1 ≤ T) (hr : 0 < j.cap) (hu : j.cap ≤ 1) (o p u v : j.Vertex) :
    -j.edgeFloor T o p u v ≤ j.costPair o p u v x y ∧
      j.costPair o p u v x y ≤ j.edgeFloor T o p u v + j.touch T o p * j.impact o p x y := by
  let C := j.edgeFloor T o p u v
  have hp (k : Fin j.n) := (hx.within o k).pair (hy.within p k) hl ht hr hu u v
  have he : (∑ _ : Fin j.n, j.s * C) ≤ C := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    exact mul_le_of_le_one_left (j.edgeFloor_nn hl ht _ _ _ _) ((j.inner_duration hτ).trans hτ')
  have hs := (j.step_pos hτ).le
  constructor
  · refine (neg_le_neg he).trans ?_
    rw [← sum_neg_distrib]
    exact sum_le_sum fun k _ ↦ by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (hp k).1 hs
  refine le_trans ?_ (add_le_add he (le_refl _))
  rw [impact,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  rw [mul_left_comm (j.touch T o p) j.s,← mul_add,
    show j.tagPosition x k - (p+j.tagPosition y k-o) =
      o + j.tagPosition x k - (p + j.tagPosition y k) by abel]
  exact mul_le_mul_of_nonneg_left (hp k).2 hs

end PathGrid

end CoulombBEC
