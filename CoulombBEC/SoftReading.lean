module

public import CoulombBEC.SurveyDerivative

/-!
# An adaptive signed choice of all dipoles
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] {N : ℕ} {ℓ B : ℝ} {f : Torus N → ℝ}
    {b : Box} {g : Q → Torus b.N → ℝ}

def clipVec (B : ℝ) (f : Torus N → ℝ) : Bool → Torus N → ℝ
  | true => f
  | false => fun _ ↦ B

def readTilt (B : ℝ) (f : Torus N → ℝ) := rayCoord (clipVec B f) true

theorem clipVec_smooth (hf : BoxSmooth ℓ f) (B : ℝ) (w : Bool) : BoxSmooth ℓ (clipVec B f w) := by
  cases w
  · exact BoxSmooth.const ..
  exact hf

theorem clipVec_sum (B : ℝ) (f : Torus N → ℝ) (X : Torus N) :
    ∑ w, clipVec B f w X ^2 = f X^2 + B^2 := by rw [Fintype.sum_bool]; rfl

theorem clipVec_low (hb : 1 ≤ B) (f : Torus N → ℝ) (X : Torus N) :
    1/2 ≤ ∑ w, clipVec B f w X ^ 2 := by
  rw [clipVec_sum]
  nlinarith only [hb,sq_nonneg (f X)]

omit [Fintype Q] in
theorem readTilt_valid (hb : 1 ≤ B) (hg : ∀ q, BoxSmooth b.side (g q)) :
    ProbeTilt b (fun q ↦ readTilt B (g q)) := by
  refine ⟨fun q ↦ rayCoord_smooth (clipVec_smooth (hg q) B)
      (clipVec_low hb (g q)) true,fun q X ↦ ?_⟩
  have hh := rayCoord_unit (clipVec_low hb (g q)) X
  rw [Fintype.sum_bool] at hh
  change |rayCoord (clipVec B (g q)) true X| ≤ 1
  apply abs_le.mpr
  constructor <;> nlinarith only [hh,sq_nonneg (rayCoord (clipVec B (g q)) false X)]

theorem readTilt_high (hb : 1 ≤ B) {X : Torus N} (hf : B ≤ |f X|) :
    1/2 ≤ readTilt B f X ^ 2 := by
  rw [readTilt,rayCoord_sq,clipVec_sum,clipVec]
  have he := pow_le_pow_left₀ (zero_le_one.trans hb) hf 2
  rw [sq_abs] at he
  rw [le_div_iff₀ (by nlinarith only [hb,he])]
  linarith only [he]

theorem readTilt_gain (hb : 1 ≤ B) (f : Torus N → ℝ) (X : Torus N) :
    B * readTilt B f X ^2 ≤ readTilt B f X * f X := by
  let L := rayLength (clipVec B f) X
  have hl : 0 < L := rayLength_pos (clipVec_low hb f) X
  have he : L^2 = f X^2 + B^2 := (rayLength_sq ..).trans (clipVec_sum ..)
  have hx : B ≤ L := by nlinarith only [he,hl,sq_nonneg (f X)]
  change B * (f X * L⁻¹)^2 ≤ f X * L⁻¹ * f X
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (f X))]

theorem readTilt_d (hb : 1 ≤ B) (hl : 0 < ℓ) (hf : BoxSmooth ℓ f) (a : Axis N) (X : Torus N) :
    |axisD ℓ a (readTilt B f) X| ≤ 2 * |axisD ℓ a f X| := by
  have he := rayCoord_grad (clipVec_smooth hf B) (clipVec_low hb f) hl a X
  rw [clipVec_sum,Fintype.sum_bool,Fintype.sum_bool,clipVec,clipVec,axisD_const,
    Pi.zero_apply,show (0:ℝ)^2=0 by norm_num,add_zero] at he
  have hL : 1 ≤ f X ^2 + B ^2 := by nlinarith only [hb,sq_nonneg (f X)]
  have ht := (le_add_of_nonneg_right (sq_nonneg (axisD ℓ a (rayCoord (clipVec B f) false) X))
    (a:=(axisD ℓ a (rayCoord (clipVec B f) true) X)^2)).trans
      ((le_mul_of_one_le_right (add_nonneg (sq_nonneg _) (sq_nonneg _)) hL).trans he)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,sq_abs,show (2:ℝ)^2=4 by norm_num]
  exact ht

theorem readTilt_joint (hb : 1 ≤ B) (hg : ∀ q, BoxSmooth b.side (g q)) (X : Torus b.N) :
    jointDir b.side (fun q ↦ readTilt B (g q)) X ≤ 4 * jointDir b.side g X := by
  unfold jointDir
  rw [mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  have ht := sum_le_sum (s:=univ) fun q _ ↦ readTilt_d hb b.side_pos (hg q) a X
  rw [← mul_sum] at ht
  exact (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) ht 2).trans_eq (by ring)

end CoulombBEC
