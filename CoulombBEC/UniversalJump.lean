module

public import CoulombBEC.StepBudget

/-!
# A bound simultaneous over the entire displacement window
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {ι : Type*} {l : Filter ι} {B : ι → Box} {f : (i : ι) → Amp (B i).N}
    {G : (i : ι) → FieldFn (B i).N} {W δ : ℝ}

theorem window_step (h : ∀ i, Ground (B i) (f i)) (hw : ∀ i, RealWave (G i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hW : 0 ≤ W) :
    ∀ᶠ i in l, ∀ z, siteRadius (B i).side z ≤ W → len (B i) (step (B i) (G i) z) ≤ scale := by
  classical
  have pick (i : ι) : ∃ z, siteRadius (B i).side z ≤ W ∧
      (coherenceDifference (B i) (f i) z ≤ 1 →
        ∀ y, siteRadius (B i).side y ≤ W → coherenceDifference (B i) (f i) y ≤ 1) := by
    by_cases hk : ∀ y, siteRadius (B i).side y ≤ W → coherenceDifference (B i) (f i) y ≤ 1
    · exact ⟨0,by simpa using hW,fun _ ↦ hk⟩
    push Not at hk
    obtain ⟨z,hz,he⟩ := hk
    exact ⟨z,hz,fun hh ↦ (he.not_ge hh).elim⟩
  choose r hr ht using pick
  have hc (i : ι) : ChordBound (B i).side (r i) (W^2) := by
    have hx := shiftBy_chord (B i).side (siteLift (B i).side (r i))
    rw [lift_shift (B i).side_pos,lift_norm (B i).side_pos] at hx
    exact fun q ↦ (hx q).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (radius_nn (B i).side_pos _) (hr i) 2) (energy_nonneg ..))
  have he := coherence_limit h hl hd (sq_nonneg W) (Eventually.of_forall hc)
  filter_upwards [he.eventually_le_const zero_lt_one] with i hi z hz
  exact step_budget (h i) (hw i) z (ht i hi z hz)

end Walk

end CoulombBEC
