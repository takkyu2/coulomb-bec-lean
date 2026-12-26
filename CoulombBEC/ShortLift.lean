module

public import CoulombBEC.Displacement
public import CoulombBEC.RelativeSite
public import CoulombBEC.PhysicalLine
public import CoulombBEC.RadialTorus

/-!
# Local physical coordinates for periodic pair multipliers
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {i j : Fin N} {a : Three}

@[fun_prop] theorem siteLift_measurable (ℓ : ℝ) : Measurable (siteLift ℓ) := by
  have h (i : Three) : Measurable (fun z : Site ↦
      ℓ * (AddCircle.equivIoc 1 (-1/2) (z i)).val) :=
    measurable_const.mul (measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc 1 (-1/2)).measurable.comp (measurable_pi_apply i)))
  exact (MeasurableEquiv.toLp 2 (Three → ℝ)).measurable.comp (Measurable.of_eval h)

theorem shift_lift_small (hl : 0 < ℓ) {x : Space} (hx : ‖x‖ < ℓ/2) :
    siteLift ℓ (shiftBy ℓ x) = x := by
  ext i
  have ht := (PiLp.norm_apply_le x i).trans_lt hx
  rw [Real.norm_eq_abs,abs_lt] at ht
  have hb : x i / ℓ ∈ Set.Ioc (-1/2) (-1/2+1) := by
    rw [Set.mem_Ioc,lt_div_iff₀ hl,div_le_iff₀ hl]
    constructor <;> linarith
  have he : AddCircle.equivIoc 1 (-1/2) ((x i / ℓ : ℝ) : UnitAddCircle) =
      ⟨x i/ℓ,hb⟩ := by
    apply (AddCircle.equivIoc 1 (-1/2)).symm.injective
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [siteLift,shiftBy,WithLp.ofLp_toLp,he,mul_div_cancel₀ _ hl.ne']

theorem shift_axis (ℓ : ℝ) (x : Space) (a : Three) (s : ℝ) :
    shiftBy ℓ (x + s • axisUnit a) = shiftBy ℓ x + axisShift ℓ s a := by
  ext c
  by_cases h : c = a
  · simp [h,axisUnit,shiftBy,axisShift,add_div]
  simp [axisUnit,shiftBy,axisShift,h,Pi.single_eq_of_ne]

theorem shift_axis_zero (ℓ : ℝ) (a : Three) : axisShift ℓ 0 a = 0 := by
  simp [axisShift]

theorem displacement_sum (ℓ : ℝ) (a : Axis N) (s t : ℝ) :
    displacement ℓ (s+t) a = displacement ℓ s a + displacement ℓ t a := by
  ext c
  by_cases hc : c = a <;> simp [displacement,hc,Pi.single_eq_of_ne,add_div]

theorem relativeSite_displace (hne : i ≠ j) (X : Torus N) (ℓ t : ℝ) (a : Three) :
    relativeSite i j (X + displacement ℓ t (i,a)) =
      relativeSite i j X + axisShift ℓ t a := by
  rw [← place_axis]
  simp only [relativeSite,site_add,site_place,site_place_ne _ hne.symm,add_zero]
  abel

theorem lift_local_axis (hl : 0 < ℓ) {z : Site} (hz : siteRadius ℓ z < ℓ/2) (a : Three) :
    ∀ᶠ s : ℝ in 𝓝 0, siteLift ℓ (z + axisShift ℓ s a) = siteLift ℓ z + s • axisUnit a := by
  have ht : Continuous (fun s : ℝ ↦ ‖siteLift ℓ z + s • axisUnit a‖) := by fun_prop
  have hh := ht.continuousAt (x := 0) |>.eventually (gt_mem_nhds
    (show ‖siteLift ℓ z + (0:ℝ) • axisUnit a‖ < ℓ/2 by simpa [lift_norm hl]))
  filter_upwards [hh] with s hs
  simpa only [shift_axis,lift_shift hl] using shift_lift_small hl
    (x := siteLift ℓ z + s • axisUnit a) hs

end CoulombBEC
