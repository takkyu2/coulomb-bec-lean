module

public import CoulombBEC.TransverseSum

/-!
# Two representations of a kept row with at most one jumping end
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

theorem lone_mark {α : Type} {s : Finset α} (a : α) {p : α → Prop}
    (ha : ∀ i ∈ s, p i → i = a) {f : α → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hf : ∀ i ∈ s, p i → f i ≤ v) (he : ∀ i ∈ s, ¬p i → f i = 0) :
    (∑ i ∈ s, f i) ≤ v := by
  by_cases h : ∃ i ∈ s, p i
  · obtain ⟨i, hi, hp⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · exact hf i hi hp
    exact fun k hk hki ↦ he k hk fun hp' ↦ hki ((ha k hk hp').trans (ha i hi hp).symm)
  rw [sum_eq_zero fun i hi ↦ he i hi (fun hp ↦ h ⟨i,hi,hp⟩)]
  exact hv

namespace PathGrid

open Curve

variable {b : Box} {τ D T : ℝ} {m : ℕ} {P Q : Curve b D m}
  {s t : Finset (Fin b.N)} {j : PathGrid b τ} {o u : j.Point}

def location (j : PathGrid b τ) (o : j.Point) (i : Fin b.N) : Site := meshSite (o i)

theorem gap_location (j : PathGrid b τ) (o u : j.Point) (i k : Fin b.N) :
    j.gap (o i) (u k) = j.location o i - j.location u k := map_sub meshSite _ _

theorem mono_decay (j : PathGrid b τ) (o u : j.Point) (i k : Fin b.N) :
    monoWeight b.side (j.gap (o i) (u k)) =
      decay 1 (spatial b (j.location o i) (j.location u k)) := by
  rw [monoWeight,gap_location,spatial,decay,pow_one]

theorem ray_decay (j : PathGrid b τ) (o u : j.Point) (i k : Fin b.N) :
    rayWeight b.side (j.gap (o i) (u k)) =
      decay 2 (spatial b (j.location o i) (j.location u k)) := by
  rw [rayWeight,gap_location,spatial,decay]

theorem neutral_decay (j : PathGrid b τ) (o : j.Point) (i k : Fin b.N) :
    neutralWeight b.side (j.gap (o i) (o k)) =
      decay 3 (spatial b (j.location o i) (j.location o k)) := by
  rw [neutralWeight,gap_location,spatial,decay]

structure KeptRow (j : PathGrid b τ) (P Q : Curve b D m)
    (s : Finset (Fin b.N)) (o u : j.Point) where
  moved : P.Samples s (j.location o)
  home : P.Samples s (j.location u)
  tag : Fin b.N
  unique : ∀ i ∈ s, o i ≠ u i → i = tag
  away : ∀ i ∈ s, o i ≠ u i → P.sep Q (moved.level i) = P.endGap Q
  base : ∀ i ∈ s, o i ≠ u i → P.sep Q (home.level i) = P.endGap Q

end PathGrid

end CoulombBEC
