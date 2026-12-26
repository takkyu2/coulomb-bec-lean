module

public import CoulombBEC.GridEndpoint

/-!
# Normalized finite endpoints with both exact symmetries
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {f : Amp b.N} {A : Torus b.N → ℝ} {ε : ℝ}
    {N : ℕ} {m : ℕ+} {F G : FieldFn N}

theorem waveSize_sub_swap (F G : FieldFn N) : waveSize (F-G) = waveSize (G-F) := by
  unfold waveSize normSq
  simp_rw [Pi.sub_apply,norm_sub_rev (F _) (G _)]

theorem waveSize_reverse (hf : MemLp F 2 volume) (hg : MemLp G 2 volume) :
    |waveSize F - waveSize G| ≤ waveSize (F-G) := by
  rw [waveSize_eq hf,waveSize_eq hg,waveSize_eq (hf.sub hg),hf.toLp_sub hg]
  exact abs_norm_sub_norm_le _ _

theorem Ground.wave_unit (h : Ground b f) {G : FieldFn b.N} (hg : RealWave G f) :
    waveSize G = 1 := by rw [waveSize,hg.mass_eq,h.2.2.1,Real.sqrt_one]

theorem GridEndpoint.normalize {u : Sites N m → ℝ} (h : GridEndpoint u) (hu : 0 < rms u) :
    ∃ v, GridEndpoint (m:=m) (N:=N) v ∧ rms v = 1 ∧
      waveSize (meshLift v - meshLift u) = |rms u - 1| := by
  let v (x : Sites N m) := (rms u)⁻¹ * u x
  have he : meshLift v = fun X ↦ ((rms u)⁻¹:ℝ) * meshLift u X := by
    funext X
    simp only [meshLift,stepLift,v,Complex.ofReal_mul]
  refine ⟨v,⟨fun x ↦ mul_pos (inv_pos.mpr hu) (h.pos x),fun σ x ↦ by simp only [v,h.symmetric],
    fun j x ↦ by simp only [v,h.homogeneous]⟩,?_,?_⟩
  · rw [← meshLift_size,he,waveSize_scale,meshLift_size,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hu),inv_mul_cancel₀ hu.ne']
  have hh : meshLift v - meshLift u =
      fun X ↦ ((rms u)⁻¹-1:ℝ) * meshLift u X := by
    funext X
    rw [Pi.sub_apply,he,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
  rw [hh,waveSize_scale,meshLift_size,Complex.norm_real,Real.norm_eq_abs,
    show |(rms u)⁻¹ - 1| * rms u = |((rms u)⁻¹ - 1)*rms u| by
      rw [abs_mul,abs_of_pos hu],sub_mul,inv_mul_cancel₀ hu.ne',one_mul,abs_sub_comm]

theorem Ground.unit_endpoint (h : Ground b f) (hf : RealWave (liftR A) f)
    (ha : ∀ X, 0 ≤ A X) (he : 0 < ε) :
    ∀ᶠ m : ℕ+ in atTop, ∃ u : Sites b.N m → ℝ, GridEndpoint u ∧ rms u = 1 ∧
      waveSize (meshLift u - liftR A) ≤ ε := by
  filter_upwards [h.grid_endpoint hf ha (lt_min (half_pos zero_lt_one) (half_pos he))]
    with m hm
  obtain ⟨u,hu,hh⟩ := hm
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh
  have hb := waveSize_reverse (meshLift_lp u) hf.lp
  rw [meshLift_size,h.wave_unit hf] at hb
  have hp : 0 < rms u := by linarith only [h₁,(neg_le_abs _).trans hb]
  obtain ⟨v,hv,hv',hv''⟩ := hu.normalize hp
  refine ⟨v,hv,hv',?_⟩
  have ht := waveSize_triangle (meshLift_lp v) (meshLift_lp u) hf.lp
  rw [hv''] at ht
  linarith only [ht,hb,h₂]

end CoulombBEC
