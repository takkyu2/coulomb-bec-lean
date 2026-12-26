module

public import CoulombBEC.SingularWeight
public import CoulombBEC.FieldLinear

/-!
# Dominated convergence against relative gradients allows an inverse-square singularity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {A Y : FieldFn N} {U : ℝ → FieldFn N}

structure Tame (ℓ : ℝ) (A : FieldFn N) (U : ℝ → FieldFn N) (Y : FieldFn N) : Prop where
  meas : ∀ᶠ ε in 𝓝[>] (0:ℝ), AEStronglyMeasurable (U ε) volume
  limit : ∀ᵐ X, Tendsto (fun ε ↦ U ε X) (𝓝[>] 0) (𝓝 (Y X))
  dominates : ∃ (C : ℝ) (G : Torus N → ℝ), MemLp G 2 volume ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᵐ X, ‖U ε X‖ ≤ C * (collisionWeight ℓ X * ‖A X‖) + G X

variable {b : Box} {ψ z : Amp b.N}

namespace WaveFrame

variable (A : WaveFrame b.side ψ) (B : WaveFrame b.side z)

theorem tame_pair (h : Ground b ψ) (hz : Domain b.side z) (a : Axis b.N)
    {U : ℝ → FieldFn b.N} {Y : FieldFn b.N} (hu : Tame b.side A.val U Y) :
    Tendsto (fun ε ↦ wavePair (A.rel B a) (U ε)) (𝓝[>] 0) (𝓝 (wavePair (A.rel B a) Y)) := by
  have hr := (A.rel_form B h hz).1 a
  obtain ⟨C,G,hg,hc⟩ := hu.dominates
  have hi := ((A.rel_cross B a h hz).const_mul C).add (hr.norm.integrable_mul hg)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact hu.meas.mono fun ε hε ↦ (conjugate_lp hr).aestronglyMeasurable.mul hε
  · refine hc.mono fun ε hε ↦ hε.mono fun X hx ↦ ?_
    rw [norm_mul,Complex.norm_conj]
    refine (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans (le_of_eq ?_)
    simp only [Pi.add_apply,Pi.mul_apply]
    ring
  exact hu.limit.mono fun X hx ↦ hx.const_mul _

theorem tame_flux (h : Ground b ψ) (hz : Domain b.side z)
    {U : ℝ → VectorWave b.N} {Y : VectorWave b.N}
    (hu : ∀ a, Tame b.side A.val (fun ε ↦ U ε a) (Y a)) :
    Tendsto (fun ε ↦ A.fluxFunctional B (U ε)) (𝓝[>] 0) (𝓝 (A.fluxFunctional B Y)) :=
  tendsto_finsetSum _ fun a _ ↦ A.tame_pair B h hz a (hu a)

end WaveFrame

end CoulombBEC
