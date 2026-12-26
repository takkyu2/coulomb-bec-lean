module

public import CoulombBEC.SineChoice

/-!
# Ground-state transform of a variational improvement by a bounded weight
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {W Y : Torus N → ℝ} {b : Box} {U : Site → ℝ}
    {ψ : Amp b.N} {F : FieldFn b.N} {H : Torus b.N → ℝ}
variable {v : Torus N → ℝ} {V : Torus b.N → ℝ}

theorem BoxSmooth.dir_smul (hv : BoxSmooth ℓ v) (hl : 0 < ℓ) (r : ℝ) (X : Torus N) :
    realDir ℓ (r • v) X = r^2 * realDir ℓ v X := by
  simp only [realDir,hv.d_scale hl,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]

theorem expect_chord (hf : MemLp F 2 volume) (hc : Continuous H) (hv : Continuous V) :
    Tendsto (fun t ↦ expect F (fun X ↦ H X * chord (V X) t)) (𝓝[≠] 0)
      (𝓝 (expect F (fun X ↦ H X * V X^2))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun X ↦ |H X| * V X^2 * ‖F X‖^2) (Eventually.of_forall fun t ↦ ?_)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun X ↦ ?_)
    (expect_int hf (hc.abs.mul (hv.pow 2))) (ae_of_all _ fun X ↦ ?_)
  · refine (expect_int hf (hc.mul ?_)).aestronglyMeasurable
    unfold chord
    fun_prop
  · rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖F X‖),
      abs_of_nonneg (show 0 ≤ chord (V X) t from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (chord_le _ _) (abs_nonneg _))
      (sq_nonneg _)
  · exact ((chord_limit _).const_mul _).mul_const _

theorem Ground.form_gain (h : Ground b ψ) (hF : RealWave F ψ)
    (hu : SiteKernel b U (green b.side)) (hc : Continuous H)
    (hw : TestFloor b.side (form b.side ψ) (pairPotential b U - H))
    (hv : BoxSmooth b.side V) :
    expect F (fun X ↦ H X * V X^2) ≤ expect F (realDir b.side V) := by
  refine le_of_tendsto (expect_chord hF.lp hc (hv.cont b.side_pos)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  have hh := h.sine_gain hF hu hc hw (hv.scale (t/2))
  rw [show realDir b.side ((t/2) • V) = fun X ↦ (t/2)^2 * realDir b.side V X from
    funext (hv.dir_smul b.side_pos _),expect_scale] at hh
  refine (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (show t/2 ≠ 0 by positivity))).mp ?_
  rw [← expect_scale]
  refine le_trans (le_of_eq ?_) hh
  congr 1
  funext X
  simp only [chord,Pi.smul_apply,smul_eq_mul,show V X * t / 2 = t/2 * V X by ring]
  field_simp

theorem Ground.placement_gain (h : Ground b ψ) (hF : RealWave F ψ)
    {ι : Type} [Fintype ι] {L : ι → Site → ℂ} {c : ℝ}
    {A : Fin b.N → Option ι → Torus b.N → ℝ}
    (hu : SiteKernel b U (green b.side)) (he : ∀ z, U (-z) = U z)
    (hL : ∀ r, SiteTrial b.side c (L r)) (ha : ∀ i, SmoothChoice b.side (A i))
    (hc : Continuous H) (hw : placing b c L U A ≤ᵐ[volume] pairPotential b U - H)
    (hv : BoxSmooth b.side V) :
    expect F (fun X ↦ H X * V X^2) ≤ expect F (realDir b.side V) :=
  h.form_gain hF hu hc (((h.bottom.test_floor hu).random_place hL
    (hu.real_lp.integrable (by norm_num)) he ha).mono_ae b.side_pos
    (hu.integrable.sub (cont_int hc)) hw) hv

end CoulombBEC
