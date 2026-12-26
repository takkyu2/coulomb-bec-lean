module

public import CoulombBEC.PairJet

/-!
# Simultaneous unwrapping of physical positions with derivatives in physical units
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

abbrev Positions (N : ℕ) := Axis N → ℝ

variable {N : ℕ} {ℓ : ℝ}

def wrap (ℓ : ℝ) (x : Positions N) : Torus N := fun a ↦ (↑(x a / ℓ) : UnitAddCircle)

@[fun_prop] theorem wrap_cont (ℓ : ℝ) : Continuous (wrap (N := N) ℓ) :=
  continuous_pi fun a ↦ by unfold wrap; fun_prop

theorem wrap_onto (hl : 0 < ℓ) : Function.Surjective (wrap (N := N) ℓ) := by
  intro X
  refine ⟨fun a ↦ (AddCircle.equivIoc 1 0 (X a)).val * ℓ,?_⟩
  funext a
  rw [wrap,mul_div_cancel_right₀ _ hl.ne']
  exact AddCircle.coe_equivIoc

theorem disp_zero (ℓ : ℝ) (a : Axis N) : displacement ℓ 0 a = 0 := by simp [displacement]

theorem wrap_plus (ℓ : ℝ) (x y : Positions N) : wrap ℓ (x+y) = wrap ℓ x + wrap ℓ y := by
  funext a
  simp only [wrap,Pi.add_apply,add_div,AddCircle.coe_add]

def axisBasis (a : Axis N) : Positions N := Pi.single a 1

theorem wrap_line (ℓ : ℝ) (x : Positions N) (a : Axis N) (t : ℝ) :
    wrap ℓ (x + t • axisBasis a) = wrap ℓ x + displacement ℓ t a := by
  rw [wrap_plus]
  congr 1
  funext c
  by_cases h : c = a <;> simp [wrap,axisBasis,displacement,h,Pi.single_eq_of_ne]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Torus N → E}

def BoxSmooth (ℓ : ℝ) (F : Torus N → E) := ContDiff ℝ ∞ (F ∘ wrap ℓ)

def axisD (ℓ : ℝ) (a : Axis N) (F : Torus N → E) (X : Torus N) :=
  deriv (fun t ↦ F (X + displacement ℓ t a)) 0

theorem BoxSmooth.line (h : BoxSmooth ℓ F) (x : Positions N) (a : Axis N) :
    HasDerivAt (fun t ↦ F (wrap ℓ x + displacement ℓ t a))
      (fderiv ℝ (F ∘ wrap ℓ) x (axisBasis a)) 0 := by
  have hm : HasDerivAt (fun s : ℝ ↦ x + s • axisBasis a) (axisBasis a) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (axisBasis a)).const_add x
  have hd := (show ContDiff ℝ ∞ (F ∘ wrap ℓ) from h).differentiable (by simp)
  simpa only [Function.comp_def,wrap_line,zero_smul,add_zero] using
    (hd (x + (0:ℝ) • axisBasis a)).hasFDerivAt.comp_hasDerivAt 0 hm

theorem BoxSmooth.d (h : BoxSmooth ℓ F) (a : Axis N) : BoxSmooth ℓ (axisD ℓ a F) := by
  have he : (axisD ℓ a F) ∘ wrap ℓ = fun x ↦ fderiv ℝ (F ∘ wrap ℓ) x (axisBasis a) :=
    funext fun x ↦ (h.line x a).deriv
  unfold BoxSmooth at *
  rw [he]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem wrap_open (hl : 0 < ℓ) : IsOpenMap (wrap (N := N) ℓ) := by
  have hh : IsOpenMap (fun t : ℝ ↦ ((t/ℓ:ℝ):UnitAddCircle)) := by
    have hq : IsOpenMap (fun t : ℝ ↦ (t:UnitAddCircle)) := QuotientAddGroup.isOpenMap_coe
    simpa only [Function.comp_def,smul_eq_mul,inv_mul_eq_div] using
      hq.comp (isOpenMap_smul₀ (α := ℝ) (inv_ne_zero hl.ne'))
  have hs : Function.Surjective (fun t : ℝ ↦ ((t/ℓ:ℝ):UnitAddCircle)) := by
    intro u
    refine ⟨(AddCircle.equivIoc 1 0 u).val * ℓ,?_⟩
    dsimp only
    rw [mul_div_cancel_right₀ _ hl.ne']
    exact AddCircle.coe_equivIoc
  exact IsOpenMap.piMap (f := fun _ : Axis N ↦ fun t : ℝ ↦ ((t/ℓ:ℝ):UnitAddCircle))
    (fun _ ↦ hh) (Eventually.of_forall fun _ ↦ hs)

theorem BoxSmooth.cont (h : BoxSmooth ℓ F) (hl : 0 < ℓ) : Continuous F :=
  ((wrap_open hl).isQuotientMap (wrap_cont ℓ) (wrap_onto hl)).continuous_iff.mpr
    (show ContDiff ℝ ∞ (F ∘ wrap ℓ) from h).continuous

theorem BoxSmooth.slope (h : BoxSmooth ℓ F) (hl : 0 < ℓ) (a : Axis N) (X : Torus N) :
    HasDerivAt (fun t ↦ F (X + displacement ℓ t a)) (axisD ℓ a F X) 0 := by
  obtain ⟨x,rfl⟩ := wrap_onto hl X
  have hh := h.line x a
  rw [axisD,hh.deriv]
  exact hh

theorem BoxSmooth.slope_at (h : BoxSmooth ℓ F) (hl : 0 < ℓ) (a : Axis N)
    (X : Torus N) (t : ℝ) :
    HasDerivAt (fun s ↦ F (X + displacement ℓ s a)) (axisD ℓ a F (X + displacement ℓ t a)) t := by
  have hh := h.slope hl a (X + displacement ℓ t a)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simp only [zero_add,disp_zero,add_zero,displacement_sum,← add_assoc] at hh ⊢
  exact hh

end CoulombBEC
