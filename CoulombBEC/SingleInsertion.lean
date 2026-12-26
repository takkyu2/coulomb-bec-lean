module

public import CoulombBEC.ConditionalMass
public import CoulombBEC.FeasiblePins

/-!
# Identity for a single sampled replacement including its proposal denominator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ M e : ℝ} {j : PathGrid b τ}
    {I : Finset (Fin b.N)} {D P : j.Layout}

theorem Fine.proposal (h : j.Fine M) (hl : 1 ≤ b.side) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hu : τ ≤ tubeTime) (hp : P.outside D I)
    (hr : ∀ i ∈ I, D.reachable i) {y : j.Tracks} (hy : P.withPins e I y ≠ 0) :
    ∃ z, 0 < D.withPins e I z ∧ ∀ i ∉ I, z i = y i := by
  have ha (i) : ∃ v, 0 < j.pin (D.terminal i - D.initial i) v ∧
      (i ∈ I → j.activeTrack (D.radius i) v) ∧ (i ∉ I → v = y i) := by
    by_cases hi : i ∈ I
    · obtain ⟨v,hv,hh⟩ := h.available hl hτ ht hu (D.pos i) (hr i hi)
      exact ⟨v,hv,fun _ ↦ hh,fun hn ↦ False.elim (hn hi)⟩
    rw [← hp.1 i hi,← hp.2 i hi]
    exact ⟨y i, lt_of_le_of_ne (pinnedWeight_nn b.side_pos (j.step_pos hτ) _ _)
      (P.pins hy i).symm,fun hh ↦ False.elim (hi hh),fun _ ↦ rfl⟩
  choose z hz using ha
  refine ⟨z,?_,fun i hi ↦ (hz i).2.2 hi⟩
  rw [Layout.withPins,bundle_eq,flag_yes (fun i hi ↦ (hz i).2.1 hi),mul_one]
  exact mul_pos (prod_pos fun i _ ↦ (hz i).1) (exp_pos _)

theorem Fine.single_identity (h : j.Fine M) (hl : 1 ≤ b.side) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hu : τ ≤ tubeTime) (hp : P.outside D I)
    (W : j.Tracks → ℝ) (hr : ∀ y, P.withPins e I y ≠ 0 → W y ≠ 0 → ∀ i ∈ I, D.reachable i) :
    (𝔼 x, j.pinnedPath e D.initial D.terminal x * j.score e I D P W x) =
      𝔼 y, W y * P.withPins e I y := by
  simp only [score,← mul_assoc]
  exact insert_mass (D.withPins_nn hτ e I)
    fun y hy hw ↦ h.proposal hl hτ ht hu hp (hr y hy hw) hy

end PathGrid

end CoulombBEC
