module

public import CoulombBEC.ContinuumTransfer

/-!
# Normalization and event comparison on the unrounded time skeleton
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

variable {b : Box} {f : Amp b.N} {A : Torus b.N → ℝ} {τ E : ℝ} {n : ℕ} {m : ℕ+}

theorem history_integral (V : (Fin (n+2) → Sites b.N m) → ℝ) :
    (∫ X : History b.N n, V (roundPath m X)) = 𝔼 y, V y := by
  have hi : (volume : Measure (History b.N n)).IsAddRightInvariant := by
    refine ⟨fun y ↦ ?_⟩
    exact (measurePreserving_pi (fun _ ↦ (volume : Measure (Torus b.N)))
      (fun _ ↦ volume) (f:=fun i : Fin (n+2) ↦ (· + y i))
      (fun i ↦ measurePreserving_add_right volume (y i))).map_eq
  exact (history_mesh m b.N n).mean V

theorem Ground.path_mass (h : Ground b f) (hf : RealWave (liftR A) f)
    (ha : ∀ X, 0 ≤ A X) (hl : 1 < b.side/2) (hτ : 0 < τ) (ht : τ ≤ 1) :
    Tendsto (fun D ↦ ∫ X : History b.N (clockInterior D),
      pointKernel b (form b.side f) (clockStep τ D) X * endPair (liftR A) X) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp := Metric.tendsto_nhds.mp (grid_total b (form b.side f) (liftR A) hτ ht)
    _ (half_pos he)
  filter_upwards [h.path_approximation hf ha hl hτ hp] with D hd
  obtain ⟨m,r,ρ,u,hu,_,hv⟩ := (hd Set.univ _ (half_pos he)).exists
  rw [setIntegral_univ,setIntegral_univ,history_integral (b:=b)] at hv
  rw [Real.dist_eq] at hu ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt hv hu).trans_eq (add_halves _))

theorem PathGrid.Valid.project (j : PathGrid b τ) (h : j.Valid E) (hτ : 0 < τ)
    (S : Set (History b.N j.n)) (hs : MeasurableSet S)
    (P : j.Path → Prop) (hp : ∀ X ∈ S, P (roundPath j.m X)) :
    (∫ X in S, j.weight E (roundPath j.m X)) ≤ j.chance E P := by
  let H := fun y ↦ j.weight E y * flag (P y)
  rw [← integral_indicator hs]
  unfold chance average
  rw [← history_integral (b:=b)]
  refine integral_mono (((history_mesh _ _ _).int _).indicator hs)
    ((history_mesh j.m b.N j.n).int H) (fun X ↦ ?_)
  by_cases hx : X ∈ S
  · rw [Set.indicator_of_mem hx]
    simp only [flag_yes (hp _ hx),mul_one,le_refl]
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (h.positive hτ _).le (flag_nn _)

theorem Ground.path_event (h : Ground b f) (hf : RealWave (liftR A) f)
    (ha : ∀ X, 0 ≤ A X) (hl : 1 < b.side/2) (hτ : 0 < τ)
    (P : (j : PathGrid b τ) → j.Path → Prop) {C : ℝ}
    (hP : ∀ᶠ j in refinements b τ (form b.side f) (liftR A), j.chance (form b.side f) (P j) ≤ C) :
    ∀ᶠ D : ℕ in atTop, ∀ S : Set (History b.N (clockInterior D)), MeasurableSet S →
      (∀ᶠ m : ℕ+ in atTop, ∀ r ρ u, ∀ X ∈ S, P ⟨r,D,ρ,m,u⟩ (roundPath m X)) →
      (∫ X in S, pointKernel b (form b.side f) (clockStep τ D) X * endPair (liftR A) X) ≤ C := by
  filter_upwards [h.path_approximation hf ha hl hτ hP] with D hd S hs hS
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨m,hm,r,ρ,u,hu,hv,hw⟩ := (hS.and (hd S ε he)).exists
  let j : PathGrid b τ := ⟨r,D,ρ,m,u⟩
  have hh := (PathGrid.Valid.project j hv hτ S hs (P j) (hm r ρ u)).trans hu
  exact sub_le_iff_le_add'.mp ((sub_le_sub_left hh _).trans ((le_abs_self _).trans hw))

end CoulombBEC
