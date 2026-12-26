module

public import CoulombBEC.SeparatedInteractions

/-!
# Uniform inverse-square and contact row bounds under two changes of endpoints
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

structure AmbientRows (j : PathGrid b τ) (I : Finset (Fin b.N)) (o u : j.Point)
    (L : ℝ) : Prop where
  home : ∀ z, rayCount b I (meshConfig u) z ≤ L
  changes : (∑ k ∈ I, flag (o k ≠ u k)) ≤ 2

theorem samples_count (A : P.Samples s (j.location u)) (B : Q.Samples t (j.location u))
    (z : Site) : rayCount b (s ∪ t) (meshConfig u) z ≤ 2*tubeSum D := by
  let f := fun i ↦ decay 2 (spatial b (j.location u i) z)
  have he : (∑ i ∈ s ∪ t, f i) + (∑ i ∈ s ∩ t, f i) =
      (∑ i ∈ s, f i) + (∑ i ∈ t, f i) := sum_union_inter
  have hn : 0 ≤ ∑ i ∈ s ∩ t, f i :=
    sum_nonneg fun _ _ ↦ (decay.pos _ (spatial.nn ..)).le
  change (∑ i ∈ s ∪ t, f i) ≤ _
  have hh : (∑ i ∈ s, f i) ≤ tubeSum D := A.ambient z
  have hk : (∑ i ∈ t, f i) ≤ tubeSum D := B.ambient z
  linarith only [he,hn,hh,hk]

theorem moved_pair {a c : Fin b.N} (h : ∀ i ∈ I, o i ≠ u i → i = a ∨ i = c) :
    (∑ k ∈ I, flag (o k ≠ u k)) ≤ 2 := by
  have hh (v : Fin b.N) : (∑ k ∈ I, flag (k = v)) ≤ 1 :=
    lone_mark v (fun _ _ he ↦ he) zero_le_one (fun _ _ _ ↦ flag_le _)
      (fun _ _ hn ↦ by rw [flag,ite_eq_right hn])
  have he (i) (hi : i ∈ I) : flag (o i ≠ u i) ≤ flag (i = a) + flag (i = c) := by
    by_cases hc : o i ≠ u i
    · rcases h i hi hc with e|e
      · exact (flag_le _).trans (le_add_of_le_of_nonneg (by rw [flag,ite_eq_left e]) (flag_nn _))
      exact (flag_le _).trans (le_add_of_nonneg_of_le (flag_nn _) (by rw [flag,ite_eq_left e]))
    rw [flag,ite_eq_right hc]
    exact add_nonneg (flag_nn _) (flag_nn _)
  have ha := sum_le_sum he
  rw [sum_add_distrib] at ha
  linarith only [ha,hh a,hh c]

namespace AmbientRows

variable (h : j.AmbientRows I o u L)

include h

theorem nonneg : 0 ≤ L := (rayCount_nn _ _ _ 0).trans (h.home 0)

theorem moved (z : Site) : rayCount b I (meshConfig o) z ≤ L+2 := by
  refine le_trans ?_ (add_le_add (h.home z) h.changes)
  rw [rayCount,rayCount,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  change decay 2 (spatial b (meshSite (o i)) z) ≤
    decay 2 (spatial b (meshSite (u i)) z) + flag (o i ≠ u i)
  by_cases hi : o i = u i
  · rw [hi]
    exact le_add_of_nonneg_right (flag_nn _)
  rw [flag,ite_eq_left hi]
  exact le_add_of_nonneg_of_le (decay.pos _ (spatial.nn ..)).le
    (decay.le_one _ (spatial.nn ..))

theorem rays {v : j.Point} (hv : v = o ∨ v = u) (x : j.Vertex) :
    (∑ k ∈ I, rayWeight b.side (j.gap x (v k))) ≤ L+2 := by
  have he (k) : rayWeight b.side (j.gap x (v k)) =
      rayWeight b.side (site (meshConfig v) k - meshSite x) := by
    rw [rayWeight,rayWeight,gap_flip,gap,map_sub]
    rfl
  simp only [he]
  change rayCount b I (meshConfig v) _ ≤ _
  rcases hv with rfl|rfl
  · exact h.moved _
  exact (h.home _).trans (by linarith)

end AmbientRows

end PathGrid

end CoulombBEC
