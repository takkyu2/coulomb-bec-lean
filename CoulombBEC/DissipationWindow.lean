module

public import CoulombBEC.UniversalJump
public import CoulombBEC.FaceDissipation
public import CoulombBEC.LandingSymmetries

/-!
# Volume-normalized local dissipation on actual arrival grids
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

open Turn

variable {τ E δ C W M K ε : ℝ} {j : PathGrid b τ}

def Local (j : PathGrid b τ) (E W M K ε : ℝ) :=
  ∀ (R : j.Point → Prop) (u : j.Vertex → ℝ) (U : ℝ),
    Cut R u u M → (𝔼 x,u x) = 1 → (∀ x,u x ≤ U) → 0 ≤ U → U/b.N ≤ K/b.density →
    (∀ r, validStep u r → siteRadius b.side (meshSite r) ≤ W) →
    let f := j.arrival E
    let g := Turn.restrict R f
    2*localVar u f ≤ localBill/b.density ∧
      square (Turn.shift u u g-g) ≤ 2*(variation u f + ε/b.density)

theorem grid_local (hf : MemLp F 2 volume) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hδ : 0 < δ) (hc : 0 ≤ C) (hw : ∀ z, siteRadius b.side z ≤ W →
      Fitted b F z (margin δ) C (margin δ))
    (hj : ∀ z, siteRadius b.side z ≤ W → len b (step b F z) ≤ scale)
    (he : driftRemainder M K localBill δ C b.density ≤ ε) :
    ∀ᶠ j in refinements b τ E F, Local j E W M K ε := by
  filter_upwards [landing_fit hf hτ ht hδ hw,landing_distance hf hτ ht scale,
    grid_ready b τ E F,PathGrid.arrival_l2 hτ ht] with j h1 h2 h3 h4 R u U h hu hb hp hk hr
  have hg := h3.1.1.landing_shift
  have hv (r) (hs : validStep u r) := h2 r (hj _ (hr r hs))
  constructor
  · rw [← self_jump hu]
    exact jump_uniform h.start hu hg hv
  have ha : CoversSteps u (j.arrival E) δ (C/b.density) (δ/b.density) :=
    fun r hs ↦ h1 r (hr r hs)
  exact (dissipation_rate b.density_pos hδ hc hp hk h hu hb hg h4 ha hv).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right he b.density_pos.le)) zero_le_two)

end Walk

end CoulombBEC
