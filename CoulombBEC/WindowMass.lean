module

public import CoulombBEC.WindowHat
public import CoulombBEC.WavePairing
public import CoulombBEC.HeatRemainder

/-!
# Fourier coefficients of one-label averages at a random center
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {μ : Measure Site} [IsProbabilityMeasure μ]
    {F : FieldFn N} {f : Amp N}

def windowShift (i : Fin N) (p : Torus N × Site) := p.1 + place i p.2
def windowAverage (μ : Measure Site) (F : FieldFn N) (i : Fin N) (X : Torus N) :=
  ∫ z, F (X + place i z) ∂μ
def windowChange (μ : Measure Site) (F : FieldFn N) (r : Site) (i : Fin N) (X : Torus N) :=
  windowAverage μ F i (X + place i r) - windowAverage μ F i X
def windowCost (μ : Measure Site) (r : Site) (k : Wave) :=
  ‖waveFn k r - 1‖^2 * ‖windowHat μ k‖^2

theorem windowShift_preserving (i : Fin N) :
    MeasurePreserving (windowShift i) (volume.prod μ) volume := by
  have hm : Measurable (windowShift i) := by unfold windowShift; fun_prop
  refine ⟨hm,Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs,Measure.prod_apply_symm (hm hs)]
  have he (z : Site) : volume ((fun X ↦ (X,z)) ⁻¹' (windowShift i ⁻¹' s)) = volume s :=
    (measurePreserving_add_right volume (place i z)).measure_preimage hs.nullMeasurableSet
  simp only [he,lintegral_const,measure_univ,mul_one]

theorem window_norm_le {g : Site → ℂ} (hg : Integrable g μ)
    (h2 : Integrable (fun z ↦ ‖g z‖^2) μ) :
    ‖∫ z, g z ∂μ‖^2 ≤ ∫ z, ‖g z‖^2 ∂μ := by
  let a := ∫ z, ‖g z‖ ∂μ
  have hi := integral_mono (((hg.norm).const_mul (2*a)).sub (integrable_const (a^2))) h2
    (fun z ↦ show 2*a*‖g z‖ - a^2 ≤ ‖g z‖^2 by nlinarith only [sq_nonneg (a-‖g z‖)])
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hg.norm.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hi
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm g) 2).trans
    (show a^2 ≤ _ by change 2*a*a-a^2 ≤ _ at hi; linarith only [hi])

theorem windowAverage_lp (h : MemLp F 2 volume) (i : Fin N) :
    MemLp (windowAverage μ F i) 2 volume := by
  have hp := windowShift_preserving (μ := μ) i
  have hg := hp.integrable_comp_of_integrable (h.integrable (by norm_num))
  have h2 := hp.integrable_comp_of_integrable (normSq_int h)
  have hm : AEStronglyMeasurable (windowAverage μ F i) volume :=
    hg.integral_prod_left.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2
    (h2.integral_prod_left.mono' (hm.norm.pow 2) ?_)
  filter_upwards [hg.prod_right_ae,h2.prod_right_ae] with X hx hy
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact window_norm_le hx hy

private theorem weight_integrable (h : MemLp F 2 volume) (i : Fin N)
    (v : Torus N → ℂ) (hv : Measurable v) (hm : ∀ X, ‖v X‖ ≤ 1) :
    Integrable (fun p : Torus N × Site ↦ v p.1 * F (p.1+place i p.2)) (volume.prod μ) := by
  have hf : Integrable F volume := h.integrable (by norm_num)
  have hi := (windowShift_preserving (μ := μ) i).integrable_comp_of_integrable hf
  have hc : Measurable (fun p : Torus N × Site ↦ v p.1) := hv.comp measurable_fst
  exact Integrable.bdd_mul hi (f := fun p ↦ v p.1) (c := 1)
    hc.aestronglyMeasurable (ae_of_all _ fun p ↦ hm p.1)

private theorem window_fc_swap (h : MemLp F 2 volume) (i : Fin N) (k : Config N) :
    (∫ X, ∫ z, character (-k) X * F (X + place i z) ∂μ) =
      ∫ z, (∫ X, character (-k) X * F (X + place i z)) ∂μ := by
  exact integral_integral_swap (μ := volume) (ν := μ)
    (f := fun X z ↦ character (-k) X * F (X + place i z)) (weight_integrable (μ := μ)
      h i (character (-k)) (character (-k)).continuous.measurable (fun X ↦ (character_norm _ X).le))

theorem window_fc (h : MemLp F 2 volume) (i : Fin N) (k : Config N) :
    fc (windowAverage μ F i) k = windowHat μ (k i) * fc F k := by
  rw [fc,windowHat,← integral_mul_const]
  simp only [windowAverage,← integral_const_mul,window_fc_swap h]
  apply integral_congr_ae
  filter_upwards with z
  change fc (fun X ↦ F (X+place i z)) k = waveFn (k i) z * fc F k
  rw [fc_translate,character_place]

theorem RealWave.window_sum (h : RealWave F f) (r : Site) (i : Fin N) :
    HasSum (fun k ↦ windowCost μ r (k i) * f k ^ 2) (normSq (windowChange μ F r i)) := by
  have ha := windowAverage_lp (μ := μ) h.lp i
  have hh : MemLp (windowChange μ F r i) 2 volume := (translate_norm ha (place i r)).sub ha
  refine (fourier_mass hh).congr_fun fun k ↦ ?_
  rw [show windowChange μ F r i = (fun X ↦ windowAverage μ F i (X + place i r) -
      windowAverage μ F i X) from rfl,fc_difference ha,character_place,window_fc h.lp,h.formula,
    windowCost,_root_.norm_mul,_root_.norm_mul,mul_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

end CoulombBEC
