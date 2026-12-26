module

public import CoulombBEC.MotionReturn
public import CoulombBEC.ProfileSelection

/-!
# Stable selection for every active displacement once the grid is sufficiently fine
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

open PathGrid

variable {τ E δ C W : ℝ}

def margin (δ : ℝ) := min (δ/4) (1/4)
theorem margin_pos (hδ : 0 < δ) : 0 < margin δ := lt_min (by positivity) (by norm_num)
theorem margin_le (hδ : 0 < δ) : margin δ ≤ δ := (min_le_left ..).trans (by linarith)
theorem margin_sq (hδ : 0 < δ) : (margin δ + margin δ)^2 < δ := by
  have hh : margin δ ≤ δ/4 := min_le_left ..
  have hk : margin δ ≤ 1/4 := min_le_right ..
  linarith only [hδ,hh,mul_le_mul_of_nonneg_left hk (margin_pos hδ).le]

theorem landing_fit (hF : MemLp F 2 volume) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hδ : 0 < δ) (hm : ∀ z, siteRadius b.side z ≤ W →
      Fitted b F z (margin δ) C (margin δ)) :
    ∀ᶠ j in refinements b τ E F, ∀ r : j.Vertex, siteRadius b.side (meshSite r) ≤ W →
      ∃ a, Turn.Profile (j.arrival E) r a δ (C / b.density) (δ / b.density) := by
  have he := ((landing_limit (E:=E) hF hτ ht).const_mul (√b.density)).const_mul (2+δ)
  simp only [mul_zero] at he
  filter_upwards [he.eventually_le_const (margin_pos hδ)] with j hj r hr
  obtain ⟨p,hp,hk⟩ := (hm (meshSite r) hr).enlarge (margin_le hδ) le_rfl le_rfl
  refine choose_fit hp _ _ ?_
  exact lt_of_le_of_lt (pow_le_pow_left₀ (len_nn ..) ((len_residue_near hp hδ.le hF
    (meshLift_lp (j.arrival E)) (meshSite r)).trans (add_le_add hk hj)) 2) (margin_sq hδ)

end Walk

end CoulombBEC
