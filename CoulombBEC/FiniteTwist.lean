module

public import CoulombBEC.MeshKernels
public import CoulombBEC.TwistedBounds

/-!
# Quantified order of limits for the finite exponential moments
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {L E ε s : ℝ} {U : Torus b.N → ℝ}

theorem TestFloor.finite_step (h : TestFloor b.side L (pointEnergy b - realDir b.side U))
    (hu : BoxSmooth b.side U) (hl : 1 < b.side/2) (E : ℝ) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ+ in atTop,
      MatrixCap (gridMatrix (twistedStep b.side s U (capWeight b E s ρ)) m)
        (exp (s*(E-L+ε))) := by
  filter_upwards [self_mem_nhdsWithin,h.kernel hu hl E (half_pos he)] with t ht hh
  have hd : exp (t*(E-L+ε/2)) < exp (t*(E-L+ε)) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) ht)
  filter_upwards [cap_rows hl E ht (hu.cont b.side_pos) (sub_pos.mpr hd)] with ρ hr
  exact hr.mono (fun _ hm ↦ hh.slack hd hm)

theorem BoxSmooth.finite_free {N : ℕ} {ℓ : ℝ} {V : Torus N → ℝ}
    (hv : BoxSmooth ℓ V) (hl : 0 < ℓ) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ+ in atTop,
      MatrixCap (gridMatrix (twistedHeat ℓ s V) m) (exp ε) := by
  filter_upwards [self_mem_nhdsWithin,hv.fixed_heat hl (half_pos he)] with t ht hh
  have hd := exp_lt_exp.mpr (half_lt_self he)
  exact (continuous_rows (twistedHeat_cont hl ht (hv.cont hl)) (sub_pos.mpr hd)).mono
    (fun _ hm ↦ hh.slack hd hm)

end CoulombBEC
