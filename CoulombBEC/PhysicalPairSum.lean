module

public import CoulombBEC.PhysicalTrial

/-!
# The continuous-wave potential expectation as an absolutely convergent series
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {F G : FieldFn N} {b : Box} {U : Site → ℝ}
variable {i j : Fin N} {a : Wave → ℝ}

theorem SiteKernel.real_lp (hu : SiteKernel b U a) : MemLp U 2 volume := by
  simpa only [RCLike.re_eq_complex_re,Complex.ofReal_re] using hu.lp.re

theorem SiteKernel.pair_integrable (hu : SiteKernel b U a) (hn : i ≠ j) (hf : Continuous F) :
    Integrable (fun X ↦ U (relativeSite i j X) * ‖F X‖^2) volume :=
  (hu.real_lp.comp_measurePreserving (relativeSite_preserving hn)).integrable_mul
    (show MemLp (fun X ↦ ‖F X‖^2) 2 volume from
      (hf.norm.pow 2).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem SiteKernel.pair_eval (hu : SiteKernel b U a) (hn : i ≠ j) (hf : Continuous F) :
    HasSum (fun q ↦ a q / b.volume * (fc (probabilityFn F) (transfer i j q)).re)
      (∫ X, U (relativeSite i j X) * ‖F X‖^2) := by
  let K : Site → ℂ := fun z ↦ U z
  have hl := hu.lp.comp_measurePreserving (relativeSite_preserving hn)
  have hm : MemLp (probabilityFn F) 2 volume :=
    (Complex.continuous_ofReal.comp (hf.norm.pow 2)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := fourier_prod hl hm
  have he (k) (hk : k ∉ Set.range (transfer i j)) : fc (K ∘ relativeSite i j) k = 0 := by
    by_contra hz
    exact hk ⟨k i,(fc_relative_support hn hz).symm⟩
  have ht := RCLike.hasSum_re ℂ ((transfer_injective hn).hasSum_iff
    (fun k hk ↦ by rw [he k hk,map_zero,zero_mul]) |>.mpr hs)
  simp only [Function.comp_apply,fc_relative hn hu.lp,hu.symbol,Complex.conj_ofReal,
    RCLike.re_eq_complex_re,Complex.re_ofReal_mul,probabilityFn,← Complex.ofReal_mul] at ht
  convert ht using 1
  exact (congrArg Complex.re (integral_ofReal (μ:=volume) (𝕜:=ℂ)
    (f:=fun X ↦ U (relativeSite i j X) * ‖F X‖^2))).symm

end CoulombBEC
