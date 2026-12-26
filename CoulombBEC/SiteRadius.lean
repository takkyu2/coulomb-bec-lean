module

public import CoulombBEC.SmallBall

/-!
# Physical nearest-image distance and a canonical lift in the cubic torus
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory Set

namespace CoulombBEC

variable {ℓ : ℝ}

abbrev Three := Fin 3
def siteRadius (ℓ : ℝ) (z : Site) := ℓ * ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Three ↦ UnitAddCircle)‖

def siteLift (ℓ : ℝ) (z : Site) : Space :=
  WithLp.toLp 2 (fun a ↦ ℓ * (AddCircle.equivIoc 1 (-1/2) (z a)).val)

def centeredCube : Set (Three → ℝ) :=
  {x | ∀ i, x i ∈ Set.Ioc (-1/2) (-1/2+1)}

theorem radius_nn (hl : 0 < ℓ) (z : Site) : 0 ≤ siteRadius ℓ z := mul_nonneg hl.le (norm_nonneg _)

theorem radius_sq (ℓ : ℝ) (z : Site) : siteRadius ℓ z ^ 2 = ℓ^2 * ∑ i, ‖z i‖^2 := by
  rw [siteRadius,mul_pow,PiLp.norm_sq_eq_of_L2]

@[fun_prop] theorem siteRadius_cont (ℓ : ℝ) : Continuous (siteRadius ℓ) := by
  unfold siteRadius
  fun_prop

@[simp] theorem siteRadius_zero (ℓ : ℝ) : siteRadius ℓ 0 = 0 := by simp [siteRadius]
@[simp] theorem siteRadius_neg (ℓ : ℝ) (z : Site) : siteRadius ℓ (-z) = siteRadius ℓ z := by
  simp [siteRadius]

theorem siteRadius_add (hl : 0 < ℓ) (z y : Site) :
    siteRadius ℓ (z+y) ≤ siteRadius ℓ z + siteRadius ℓ y := by
  unfold siteRadius
  rw [WithLp.toLp_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hl.le

theorem siteRadius_sub (hl : 0 < ℓ) (z y t : Site) :
    siteRadius ℓ (z-y) ≤ siteRadius ℓ (z-t) + siteRadius ℓ (y-t) := by
  simpa only [← sub_eq_add_neg,sub_sub_sub_cancel_right,siteRadius_neg] using
    siteRadius_add hl (z-t) (-(y-t))

theorem siteRadius_center (hl : 0 < ℓ) {x : Three → ℝ} (hx : x ∈ centeredCube) :
    siteRadius ℓ (fun i ↦ (x i:UnitAddCircle)) = ℓ * ‖(WithLp.toLp 2 x : Space)‖ := by
  apply (sq_eq_sq₀ (radius_nn hl _) (mul_nonneg hl.le (norm_nonneg _))).mp
  rw [radius_sq,mul_pow,EuclideanSpace.norm_sq_eq]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have he : ‖(x i:UnitAddCircle)‖ = |x i| := by
    obtain ⟨h1,h2⟩ := hx i
    rw [AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero,abs_one,abs_le]
    constructor <;> linarith
  rw [he,WithLp.ofLp_toLp,Real.norm_eq_abs]

theorem lift_shift (hl : 0 < ℓ) (z : Site) : shiftBy ℓ (siteLift ℓ z) = z := by
  funext a
  simp only [shiftBy,siteLift,WithLp.ofLp_toLp,mul_div_cancel_left₀ _ hl.ne',AddCircle.coe_equivIoc]

theorem lift_norm (hl : 0 < ℓ) (z : Site) : ‖siteLift ℓ z‖ = siteRadius ℓ z := by
  let x : Three → ℝ := fun i ↦ (AddCircle.equivIoc 1 (-1/2) (z i)).val
  have h : x ∈ centeredCube := fun i ↦ (AddCircle.equivIoc 1 (-1/2) (z i)).property
  have he : (fun i ↦ (x i:UnitAddCircle)) = z := funext fun _ ↦ AddCircle.coe_equivIoc
  have hs : siteLift ℓ z = ℓ • (WithLp.toLp 2 x : Space) := rfl
  rw [hs,norm_smul,Real.norm_eq_abs,abs_of_pos hl,← siteRadius_center hl h,he]

theorem radius_eq_zero (hl : 0 < ℓ) {z : Site} : siteRadius ℓ z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ h ▸ siteRadius_zero _⟩
  have hh := lift_shift hl z
  rw [norm_eq_zero.mp ((lift_norm hl z).trans h)] at hh
  rw [← hh]
  funext i
  simp [shiftBy]

theorem mem_smallBall (hl : 0 < ℓ) {z : Site} (hz : siteRadius ℓ z ≤ cellRadius) :
    z ∈ smallBall ℓ :=
  ⟨siteLift ℓ z,by rwa [Metric.mem_closedBall,dist_zero_right,lift_norm hl],lift_shift hl z⟩

end CoulombBEC
