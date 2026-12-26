module

public import CoulombBEC.TaggedJumps

/-!
# All kept interactions are charged to one geometric sum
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

def lineCost (D T : ℝ) :=
  (pairPrice T + 4*diffPrice T + 4*sourcePrice) * tubeCross D

theorem lineCost_pos (hd : 1 ≤ D) (ht : 0 < T) : 0 < lineCost D T := by
  have := tubeCross_pos hd
  have := sourcePrice_pos
  have := pairPrice_pos ht
  have := diffPrice_pos ht
  unfold lineCost
  positivity

theorem KeptRow.total (A : j.KeptRow P Q s o u) (B : j.KeptRow Q P t o u)
    (h : P.Together Q) (ht : 0 < T) (C : Fin b.N → ℝ)
    (he : ∀ i ∈ s, ∀ k ∈ t, ¬ j.within (2+2*T) (o i) (o k)) :
    (∑ i ∈ s, ∑ k ∈ t, j.toll T C o u i k) ≤ lineCost D T * P.score Q := by
  have heq : (∑ i ∈ s, ∑ k ∈ t, j.toll T C o u i k) =
      ∑ i ∈ s, ∑ k ∈ t, j.edgePrice T (o i) (o k) (u i) (u k) := by
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun k hk ↦ ?_
    rw [toll,edgeFloor,touch,flag,ite_eq_right (he i hi k hk),zero_mul,zero_mul,add_zero,add_zero]
  have ha := A.jump B h ht
  have hb := B.jump A h.rev ht
  rw [sum_comm, Q.score_flip] at hb
  have hc := A.two B h
  have hd := mul_le_mul_of_nonneg_left (Samples.cubic h A.moved B.moved) (pairPrice_pos ht).le
  rw [heq,lineCost]
  simp only [edgePrice,neutral_decay,sum_add_distrib,← mul_sum]
  linarith only [ha,hb,hc,hd]

theorem toll_flip (j : PathGrid b τ) (T : ℝ) (C : Fin b.N → ℝ) (o u : j.Point)
    (i k : Fin b.N) : j.toll T C o u i k = j.toll T C o u k i := by
  rw [toll,toll,edgeFloor_flip,touch_flip,add_comm (C i)]

end PathGrid

end CoulombBEC
