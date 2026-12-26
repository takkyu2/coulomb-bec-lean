module

public import CoulombBEC.DensityVarianceBound
public import CoulombBEC.MeshIntegral
public import CoulombBEC.LocalRecovery

/-!
# Normalizing sampled single-site weights before applying the population cutoff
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

def raw (m : ℕ+) (u : Site → ℝ) (x : Cell m.val) := u (meshSite x)
def normalizer (m : ℕ+) (u : Site → ℝ) := 𝔼 x, raw m u x
def normalized (m : ℕ+) (u : Site → ℝ) (x : Cell m.val) :=
  (normalizer m u)⁻¹ * raw m u x

theorem sample_limit (h : Continuous u) :
    Tendsto (fun m : ℕ+ ↦ normalizer m u) atTop (𝓝 (∫ z,u z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [site_quadrature (f:=fun p : Unit × Site ↦ u p.2)
    (h.comp continuous_snd) (half_pos he)] with m hm
  rw [Real.dist_eq]
  exact (hm ()).trans_lt (half_lt_self he)

variable {m : ℕ+} {ℓ K U' : ℝ}

theorem Weight.sample (h : Weight ℓ u K U') :
    Tendsto (fun m : ℕ+ ↦ normalizer m u) atTop (𝓝 1) := h.total ▸ sample_limit h.cont

theorem normalized_mean (hn : 0 < normalizer m u) : (𝔼 x, normalized m u x) = 1 := by
  simp only [normalized,← mul_expect]
  exact inv_mul_cancel₀ hn.ne'

theorem crowd_norm (u : Site → ℝ) (Y : Sites N m) :
    Turn.crowd (normalized m u) Y = (normalizer m u)⁻¹ * census u (meshConfig Y) := by
  simp only [Turn.crowd,normalized,← mul_expect]
  rfl

theorem raw_variation (u : Site → ℝ) (f : Sites N m → ℝ) :
    Turn.variation (raw m u) f = 𝔼 Y, f Y^2 * scatter u (meshConfig Y) := by
  refine expect_congr rfl fun Y _ ↦ ?_
  rw [mul_pow,mul_comm]
  rfl

end Fluct

end CoulombBEC
