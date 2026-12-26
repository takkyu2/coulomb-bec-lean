module

public import CoulombBEC.WeightSample
public import CoulombBEC.ArrivalTests

/-!
# Exact convergence of the normalized discrete population variance
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

variable {τ E K U' : ℝ} {m : ℕ+}

theorem normalized_variation (u : Site → ℝ) (f : Sites N m → ℝ) :
    let a := (normalizer m u)⁻¹
    Turn.variation (normalized m u) f =
      a^2 * (𝔼 Y, f Y^2 * scatter u (meshConfig Y)) +
      2*(a^2-a) * (𝔼 Y, f Y^2 * census u (meshConfig Y)) +
      (1-a^2) * (𝔼 Y, f Y^2 * 1) := by
  dsimp only
  simp only [Turn.variation,mul_expect,← expect_add_distrib]
  refine expect_congr rfl fun Y _ ↦ ?_
  rw [crowd_norm,scatter]
  ring

theorem Weight.variance_limit (h : Weight b.side u K U') (hf : MemLp F 2 volume)
    (hF : normSq F = 1) (hτ : 0 < τ) (ht : τ ≤ 1) :
    Tendsto (fun j : PathGrid b τ ↦ Turn.variation (normalized j.m u) (j.arrival E))
      (refinements b τ E F) (𝓝 (expect F (scatter u))) := by
  have ha := (h.sample.comp (grid_space b τ E F)).inv₀ one_ne_zero
  have hs := test_limit (E:=E) hf hF (scatter_cont h.cont) hτ ht
  have hc := test_limit (E:=E) hf hF (census_cont h.cont) hτ ht
  have hh := test_limit (H:=fun _ ↦ 1) (E:=E) hf hF continuous_const hτ ht
  have hh' := (((ha.pow 2).mul hs).add
    ((((ha.pow 2).sub ha).const_mul 2).mul hc)).add
      ((((ha.pow 2).const_sub 1)).mul hh)
  simp only [inv_one,one_pow,sub_self,mul_zero,zero_mul,one_mul,add_zero,Function.comp_def] at hh'
  simp only [normalized_variation]
  exact hh'

end Fluct

end CoulombBEC
