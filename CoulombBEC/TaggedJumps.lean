module

public import CoulombBEC.TaggedSamples

/-!
# Summed prices for one or two tagged jumps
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

namespace KeptRow

variable (A : j.KeptRow P Q s o u) (B : j.KeptRow Q P t o u) (h : P.Together Q)

include A B h

theorem jump (ht : 0 < T) :
    (∑ i ∈ s, ∑ k ∈ t, j.jumpPrice T (o k) (o i) (u i)) ≤
      2*diffPrice T * (tubeCross D * P.score Q) := by
  have hp := diffPrice_pos ht
  have hc := tubeCross_pos P.pace
  have hs := P.score_pos Q
  refine lone_mark A.tag A.unique (by positivity) ?_ ?_
  · intro i hi he
    have hf := Samples.quadratic h A.moved B.moved hi (A.away i hi he)
    have hg := Samples.quadratic h A.home B.moved hi (A.base i hi he)
    have hu (k) : j.jumpPrice T (o k) (o i) (u i) = diffPrice T *
        (decay 2 (spatial b (j.location o i) (j.location o k)) +
          decay 2 (spatial b (j.location u i) (j.location o k))) := by
      rw [jumpPrice,flag,ite_eq_left he,one_mul,ray_decay,ray_decay,mul_add,
        spatial.flip b (j.location o k) (j.location o i),
        spatial.flip b (j.location o k) (j.location u i)]
    simp only [hu,← mul_sum,sum_add_distrib]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hf hg) hp.le]
  intro i _ he
  exact sum_eq_zero (fun _ _ ↦ by rw [jumpPrice,flag,ite_eq_right he,zero_mul])

theorem two :
    (∑ i ∈ s, ∑ k ∈ t, j.doublePrice (o i) (o k) (u i) (u k)) ≤
      4*sourcePrice * (tubeCross D * P.score Q) := by
  have hp := sourcePrice_pos
  have hc := tubeCross_pos P.pace
  have hs := P.score_pos Q
  refine lone_mark A.tag A.unique (by positivity) ?_ ?_
  · intro i hi he
    refine lone_mark B.tag B.unique (by positivity) ?_ ?_
    · intro k hk hf
      have ha := A.away i hi he
      have hb := A.base i hi he
      have hh := add_le_add
        (add_le_add (Samples.linear h A.moved B.moved hi hk ha)
          (Samples.linear h A.moved B.home hi hk ha))
        (add_le_add (Samples.linear h A.home B.moved hi hk hb)
          (Samples.linear h A.home B.home hi hk hb))
      rw [doublePrice,flag,ite_eq_left ⟨he,hf⟩,one_mul,mono_decay,mono_decay,mono_decay,mono_decay,
        spatial.flip b (j.location o k) (j.location u i)]
      linarith only [mul_le_mul_of_nonneg_left hh hp.le]
    intro k _ hf
    rw [doublePrice,flag,ite_eq_right (fun e ↦ hf e.2),zero_mul]
  intro i _ he
  exact sum_eq_zero (fun _ _ ↦ by rw [doublePrice,flag,ite_eq_right (fun e ↦ he e.1),zero_mul])

end KeptRow

end PathGrid

end CoulombBEC
