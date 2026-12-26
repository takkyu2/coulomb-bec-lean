module

public import CoulombBEC.Refinements

/-!
# The endpoint accuracy can be chosen after fixing the time mesh and cap
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {f : Amp b.N} {τ E : ℝ}

theorem Ground.fine_event {A : Torus b.N → ℝ} (h : Ground b f)
    (hf : RealWave (liftR A) f) (ha : ∀ X, 0 ≤ A X) (hl : 1 < b.side/2) (hτ : 0 < τ)
    {P : PathGrid b τ → Prop}
    (hP : ∀ᶠ j in refinements b τ (form b.side f) (liftR A), P j) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ D : ℕ in atTop, ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ+ in atTop, ∃ u : Sites b.N m → ℝ,
        P ⟨ε,D,ρ,m,u⟩ ∧ GroundMesh b (form b.side f) (clockStep τ D) ρ m u ε ∧
        waveSize (meshLift u - liftR A) ≤ δ := by
  filter_upwards [in_refinements.mp hP,self_mem_nhdsWithin] with ε he hp
  filter_upwards [he,(clock_zero hτ).eventually (h.fine_fit hf ha hl hp)] with D hD hd
  filter_upwards [hD,hd] with r hr hv δ hδ
  filter_upwards [hr,hv (min ε δ) (lt_min hp hδ)] with m hm hu
  obtain ⟨u,hw,hs⟩ := hu
  exact ⟨u,hm _ hw (le_min_iff.mp hs).1,hw,(le_min_iff.mp hs).2⟩

end CoulombBEC
