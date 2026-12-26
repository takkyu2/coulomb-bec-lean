module

public import CoulombBEC.CircularCoordinates
public import CoulombBEC.SmoothJets
public import CoulombBEC.LabelSquares

/-!
# Uniform carré du champ for the twelve displacement tests of one label
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {ℓ : ℝ} {N : ℕ}

def directionAt (ℓ : ℝ) (i : Fin N) (d : DirectionTest) (X : Torus N) :=
  circleRead ℓ d (site X i)

theorem read_bound (b : Bool) (z : ℂ) : |componentRead b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

theorem directionAsPhase (ℓ : ℝ) (i : Fin N) (d : DirectionTest) :
    directionAt ℓ i d = fun X ↦ 2*ℓ*componentSign d.2.2 *
      componentRead d.2.1 (character (kick i (cardWave d.1)) X) := by
  funext X
  rw [character_kick]
  rfl

theorem direction_smooth (ℓ : ℝ) (i : Fin N) (d : DirectionTest) :
    BoxSmooth ℓ (directionAt ℓ i d) := by
  rw [directionAsPhase]
  have hc : BoxSmooth ℓ (fun X ↦ componentRead d.2.1 (character (kick i (cardWave d.1)) X)) :=
    (componentRead d.2.1).contDiff.comp (BoxSmooth.phase _ _)
  exact hc.scale _

theorem direction_slope (hl : 0 < ℓ) (i : Fin N) (d : DirectionTest)
    (a : Axis N) (X : Torus N) :
    |axisD ℓ a (directionAt ℓ i d) X| ≤ 2*ℓ*|component ℓ (kick i (cardWave d.1)) a| := by
  let k := kick i (cardWave d.1)
  let c := 2*ℓ*componentSign d.2.2
  let L := componentRead d.2.1
  have hd : axisD ℓ a (directionAt ℓ i d) X = c * L (axisD ℓ a (character k) X) := by
    rw [directionAsPhase]
    have hs := (BoxSmooth.phase ℓ k).slope hl a X
    exact ((L.hasFDerivAt.comp_hasDerivAt 0 hs).const_mul c).deriv
  rw [hd,abs_mul]
  have hc : |c| = 2*ℓ := by
    unfold c componentSign
    split <;> simp [abs_of_pos hl]
  rw [hc]
  refine mul_le_mul_of_nonneg_left ((read_bound _ _).trans_eq ?_) (by positivity)
  rw [phase_d,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,character_norm,
    Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul,mul_one]

theorem direction_off (hl : 0 < ℓ) (i : Fin N) (d : DirectionTest)
    {a : Axis N} (ha : a ≠ (i,d.1)) (X : Torus N) :
    axisD ℓ a (directionAt ℓ i d) X = 0 := by
  have hh := direction_slope hl i d a X
  have he : component ℓ (kick i (cardWave d.1)) a = 0 := by
    by_cases hi : a.1 = i
    · have hj : a.2 ≠ d.1 := fun hj ↦ ha (Prod.ext hi hj)
      simp [component,kick,hi,cardWave,Pi.single_eq_of_ne hj]
    · simp [component,kick,Pi.single_eq_of_ne hi]
  simpa only [he,abs_zero,mul_zero,abs_nonpos_iff] using hh

theorem direction_dir (hl : 0 < ℓ) (i : Fin N) (d : DirectionTest) (X : Torus N) :
    realDir ℓ (directionAt ℓ i d) X ≤ (4*π)^2 := by
  unfold realDir
  rw [sum_eq_single_of_mem (i,d.1) (mem_univ _) (fun _ _ h ↦ by
    rw [direction_off hl i d h,zero_pow (by decide)])]
  have hh := direction_slope hl i d (i,d.1) X
  have he : component ℓ (kick i (cardWave d.1)) (i,d.1) = mesh ℓ := by
    simp [component,kick,cardWave]
  rw [he,abs_of_pos (mesh_pos hl),mesh,show 2*ℓ * (2*π/ℓ) = 4*π by field_simp;ring] at hh
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

end CoulombBEC
