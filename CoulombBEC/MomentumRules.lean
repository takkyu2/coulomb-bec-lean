module

public import CoulombBEC.UniformFlow

/-!
# Linearity, finite sums and complexification for physical momentum derivatives
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {a c k : Axis N} {U V : FieldFn N} {F : Torus N → ℝ}
    {ι : Type*} {s : Finset ι} {X : Torus N}

namespace BoxSmooth

theorem p_mul (hu : BoxSmooth ℓ U) (hv : BoxSmooth ℓ V) (hl : 0 < ℓ) (a : Axis N) :
    pD ℓ a (U*V) = pD ℓ a U * V + U * pD ℓ a V :=
  ((hu.jet hl a).mul (hv.jet hl a)).pD_eq

theorem p_add (hu : BoxSmooth ℓ U) (hv : BoxSmooth ℓ V) (hl : 0 < ℓ) (a : Axis N) :
    pD ℓ a (U+V) = pD ℓ a U + pD ℓ a V :=
  ((hu.jet hl a).add (hv.jet hl a)).pD_eq

theorem p_sub (hu : BoxSmooth ℓ U) (hv : BoxSmooth ℓ V) (hl : 0 < ℓ) (a : Axis N) :
    pD ℓ a (U-V) = pD ℓ a U - pD ℓ a V := by
  rw [pD,hu.d_sub hv hl,smul_sub]
  rfl

theorem p_scale (hu : BoxSmooth ℓ U) (hl : 0 < ℓ) (a : Axis N) (z : ℂ) :
    pD ℓ a (z • U) = z • pD ℓ a U := ((hu.jet hl a).smul z).pD_eq

theorem p_sum {G : ι → FieldFn N} (h : ∀ i ∈ s, BoxSmooth ℓ (G i)) (hl : 0 < ℓ) (a : Axis N) :
    pD ℓ a (∑ i ∈ s, G i) = ∑ i ∈ s, pD ℓ a (G i) :=
  (AxisJet.sum fun i hi ↦ (h i hi).jet hl a).pD_eq

theorem p_real (hf : BoxSmooth ℓ F) (hl : 0 < ℓ) (a : Axis N) :
    pD ℓ a (complexifyField F) = (-Complex.I) • complexifyField (axisD ℓ a F) := by
  rw [pD,hf.d_cplx hl]

theorem pp_real (hf : BoxSmooth ℓ F) (hl : 0 < ℓ) (a c : Axis N) :
    pD ℓ c (pD ℓ a (complexifyField F)) =
      (-1:ℂ) • complexifyField (axisD ℓ c (axisD ℓ a F)) := by
  rw [hf.p_real hl,(hf.d a).cplx.p_scale hl,(hf.d a).p_real hl,smul_smul,
    neg_mul_neg,Complex.I_mul_I]

theorem p_local (hu : BoxSmooth ℓ U) (hl : 0 < ℓ) (a : Axis N) :
    (∀ᶠ t in 𝓝 (0:ℝ), U (X + displacement ℓ t a) = U X) → pD ℓ a U X = 0 := by
  intro hh
  have he := ((hu.jet hl a).diff X 0).unique
    ((hasDerivAt_const (0:ℝ) (U X)).congr_of_eventuallyEq hh)
  simpa [disp_zero] using he

end BoxSmooth

theorem pD_const (ℓ : ℝ) (a : Axis N) (z : ℂ) : pD ℓ a (fun _ ↦ z) = 0 :=
  (AxisJet.const ℓ a z).pD_eq

theorem sum_locally {G H : ι → FieldFn N} (he : ∀ i ∈ s, G i =ᶠ[𝓝 X] H i) :
    (∑ i ∈ s, G i) =ᶠ[𝓝 X] ∑ i ∈ s, H i := by
  filter_upwards [eventually_all_finset s |>.mpr he] with Y hy
  rw [Finset.sum_apply,Finset.sum_apply]
  exact sum_congr rfl hy

end CoulombBEC
