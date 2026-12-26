module

public import CoulombBEC.CloudDipoles

/-!
# Derivative cost of a bounded change of the sampling probabilities
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {Z R : Torus N → ℝ}

theorem shift_root_grad (hr : BoxSmooth ℓ R) (hz : BoxSmooth ℓ Z)
    (hl : 0 < ℓ) (X : Torus N) (hb : |Z X| ≤ 1/2) :
    realDir ℓ (fun Y ↦ R Y * Real.sqrt (1-Z Y)) X ≤
      4 * realDir ℓ R X + R X^2 * realDir ℓ Z X := by
  have hh := abs_le.mp hb
  have hp : 0 < 1-Z X := by linarith
  have h₁ := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  unfold realDir
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  have hv := (hr.varies hl a X).times
    (((Varies.fixed 1).minus (hz.varies hl a X)).root hp)
  rw [hv.value,zero_sub]
  have hsq (A B : ℝ) : (A+B)^2 ≤ 2*A^2+2*B^2 := by nlinarith only [sq_nonneg (A-B)]
  refine (hsq _ _).trans (add_le_add ?_ ?_)
  · rw [mul_pow,he]
    nlinarith only [mul_le_mul_of_nonneg_left hh.1 (sq_nonneg (axisD ℓ a R X)),
      sq_nonneg (axisD ℓ a R X)]
  rw [mul_pow,div_pow,neg_sq,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ (by positivity),mul_pow,he]
  linarith only [mul_le_mul_of_nonneg_left hh.2
    (mul_nonneg (sq_nonneg (R X)) (sq_nonneg (axisD ℓ a Z X)))]

theorem product_dir (hr : BoxSmooth ℓ R) (hz : BoxSmooth ℓ Z)
    (hl : 0 < ℓ) (X : Torus N) (hb : |Z X| ≤ 1) :
    realDir ℓ (fun Y ↦ R Y * Z Y) X ≤
      2 * realDir ℓ R X + 2 * R X^2 * realDir ℓ Z X := by
  have hk : Z X ^2 ≤ 1 := by
    have hh := abs_le.mp hb
    nlinarith only [hh.1,hh.2]
  unfold realDir
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rw [((hr.varies hl a X).times (hz.varies hl a X)).value]
  nlinarith only [sq_nonneg (axisD ℓ a R X * Z X - R X * axisD ℓ a Z X),
    mul_le_mul_of_nonneg_left hk (sq_nonneg (axisD ℓ a R X))]

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}

omit [Fintype Q] in
theorem gateTilt_dir (hu : ProbeTilt b u) (hl : 1 < b.side/2)
    (z : Q → Site) (i : Fin b.N) (q : Q) (X : Torus b.N) :
    realDir b.side (gateTilt b z u i q) X ≤ 2 * realDir b.side (pocketGate b (z q) i) X +
      2*pocketGate b (z q) i X^2 * realDir b.side (u q) X :=
  product_dir (pocketGate_smooth hl _ i) (hu.smooth q) b.side_pos X (hu.small q X)

theorem CloudDipoles.shift_cost (h : CloudDipoles b z a μ e) (m : SpatialRule b s a μ)
    (hu : ProbeTilt b u) (i : Fin b.N) (y : J) (X : Torus b.N) :
    realDir b.side (signedShift b z μ e u i y) X ≤
      ∑ q, realDir b.side (gateTilt b z u i q) X := by
  let V := fun q Y ↦ dipoleFrac μ e q y * gateTilt b z u i q Y
  have he : signedShift b z μ e u i y = fun Y ↦ ∑ q, V q Y := by
    funext Y
    exact sum_congr rfl fun q _ ↦ mul_comm _ _
  rw [he,h.apart.cost (U:=V) (i:=i) b.side_pos
    (fun q ↦ (gateTilt_smooth hu m.rad1 z i q).scale (dipoleFrac μ e q y))
    (fun q Y hY ↦ by simp [V,gateTilt_off hY])]
  refine sum_le_sum fun q _ ↦ ?_
  rw [show realDir b.side (V q) X = _ from
    realDir_scale_sq (gateTilt_smooth hu m.rad1 z i q) b.side_pos X (dipoleFrac μ e q y)]
  refine mul_le_of_le_one_left (realDir_nn ..) ?_
  have hh := abs_le.mp (h.frac m q y)
  nlinarith only [hh.1,hh.2]

end CoulombBEC
