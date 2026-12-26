module

public import CoulombBEC.PathGrid

/-!
# Order of the time, collision and spatial limits in a fixed box
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E : ℝ} {F : FieldFn b.N} {f : Amp b.N} {A : Torus b.N → ℝ}

def refinements (b : Box) (τ E : ℝ) (F : FieldFn b.N) : Filter (PathGrid b τ) :=
  (𝓝[>] (0:ℝ)).bind fun ε ↦ (atTop : Filter ℕ).bind fun D ↦
    (𝓝[>] (0:ℝ)).bind fun ρ ↦ (atTop : Filter ℕ+).bind fun m ↦
      Filter.map (fun u ↦ (⟨ε,D,ρ,m,u⟩ : PathGrid b τ))
        (Filter.principal {u | GroundMesh b E (clockStep τ D) ρ m u ε ∧ waveSize (meshLift u - F) ≤ ε})

theorem in_refinements {P : PathGrid b τ → Prop} :
    (∀ᶠ j in refinements b τ E F, P j) ↔
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ D : ℕ in atTop, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ+ in atTop,
      ∀ u, GroundMesh b E (clockStep τ D) ρ m u ε → waveSize (meshLift u - F) ≤ ε →
        P ⟨ε,D,ρ,m,u⟩ := by
  simp only [refinements,eventually_bind,eventually_map,eventually_principal,Set.mem_ofPred_eq,
    and_imp]

theorem Ground.refinable (h : Ground b f) (hf : RealWave (liftR A) f)
    (ha : ∀ X, 0 ≤ A X) (hl : 1 < b.side/2) (hτ : 0 < τ) :
    (refinements b τ (form b.side f) (liftR A)).NeBot := by
  apply neBot_iff.mpr
  intro he
  have hh : ∀ᶠ _ in refinements b τ (form b.side f) (liftR A), False := by simp [he]
  obtain ⟨ε,he',hε⟩ := ((in_refinements.mp hh).and self_mem_nhdsWithin).exists
  obtain ⟨D,hD,hd⟩ := (he'.and ((clock_zero hτ).eventually
    (h.finite_approximation hf ha hl hε hε))).exists
  obtain ⟨r,hr,hj⟩ := (hD.and hd).exists
  obtain ⟨m,hm,u,hu,hv⟩ := (hr.and hj).exists
  exact hm u hu hv

theorem grid_ready (b : Box) (τ E : ℝ) (F : FieldFn b.N) :
    ∀ᶠ j in refinements b τ E F, j.Ready E ∧ waveSize (meshLift j.u - F) ≤ j.err := by
  apply in_refinements.mpr
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ε hp he
  refine Eventually.of_forall fun D ↦ ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hr
  exact Eventually.of_forall fun m u hu hv ↦ ⟨⟨hu,hp,le_of_lt he,hr⟩,hv⟩

theorem grid_error (b : Box) (τ E : ℝ) (F : FieldFn b.N) :
    Tendsto (fun j ↦ j.err) (refinements b τ E F) (𝓝 (0:ℝ)) := by
  apply tendsto_def.mpr
  intro S hS
  apply in_refinements.mpr
  filter_upwards [mem_nhdsWithin_of_mem_nhds hS] with ε h
  exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
    Eventually.of_forall fun _ _ _ _ ↦ h

theorem grid_space (b : Box) (τ E : ℝ) (F : FieldFn b.N) :
    Tendsto (fun j ↦ j.m) (refinements b τ E F) atTop := by
  apply tendsto_def.mpr
  intro S hS
  apply in_refinements.mpr
  exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
    Eventually.of_forall fun _ ↦ Eventually.mono hS fun _ hs _ _ _ ↦ hs

theorem grid_clock (b : Box) (E : ℝ) (F : FieldFn b.N) (hτ : 0 < τ) :
    Tendsto (fun j ↦ j.s) (refinements b τ E F) (𝓝[>] (0:ℝ)) := by
  apply tendsto_def.mpr
  intro S hS
  apply in_refinements.mpr
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [(clock_zero hτ) hS] with D hd
  exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ _ _ ↦ hd

theorem grid_cap (b : Box) (τ E : ℝ) (F : FieldFn b.N) :
    Tendsto (fun j ↦ j.cap) (refinements b τ E F) (𝓝[>] (0:ℝ)) := by
  apply tendsto_def.mpr
  intro S hS
  apply in_refinements.mpr
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  filter_upwards [hS] with r hr
  exact Eventually.of_forall fun _ _ _ _ ↦ hr

theorem grid_constants {P : ℝ → ℝ → ℕ+ → Prop}
    (hτ : 0 < τ) (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ᶠ m : ℕ+ in atTop, P t r m) :
    ∀ᶠ j in refinements b τ E F, P j.s j.cap j.m := by
  apply in_refinements.mpr
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [(clock_zero hτ).eventually hh] with D hD
  filter_upwards [hD] with r hr
  filter_upwards [hr] with m hm
  exact fun _ _ _ ↦ hm

end CoulombBEC
