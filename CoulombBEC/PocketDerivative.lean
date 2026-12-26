module

public import CoulombBEC.IsolatedMarks
public import CoulombBEC.TallySlope

/-!
# The derivative of the saturating count involves only the differentiated label
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box}

theorem pocketCount_smooth (hl : 1 < b.side/2) (z : Site) :
    BoxSmooth b.side (pocketCount b z) :=
  BoxSmooth.finSum (s:=univ) fun i _ ↦
    (sampleBump_smooth b.side_pos (by norm_num : (0:ℝ) < 1/8) (by linarith) i z).sq

theorem pocketMass_smooth (hl : 1 < b.side/2) (z : Site) :
    BoxSmooth b.side (pocketMass b z) := by
  have hc := pocketCount_smooth hl z
  have hd := BoxSmooth.const (N:=b.N) b.side b.density
  have he : pocketMass b z = fun X ↦ b.density * pocketCount b z X *
      (b.density + pocketCount b z X)⁻¹ := by funext X; rw [pocketMass,div_eq_mul_inv]
  rw [he]
  exact (hd.mul hc).mul ((hd.add hc).inv (fun X ↦
    (add_pos_of_pos_of_nonneg b.density_pos (pocketCount_nn z X)).ne'))

theorem pocketCount_d (hl : 1 < b.side/2) (z : Site) (a : Axis b.N)
    (X : Torus b.N) :
    axisD b.side a (pocketCount b z) X = 2 * sampleBump b.side (1/8) a.1 z X *
      axisD b.side a (sampleBump b.side (1/8) a.1 z) X := by
  have hc (i : Fin b.N) := sampleBump_smooth b.side_pos
    (by norm_num : (0:ℝ) < 1/8) (by linarith) i z
  have he := Varies.total fun i ↦ ((hc i).varies b.side_pos a X).squares
  rw [show axisD b.side a (pocketCount b z) X = _ from he.value]
  refine sum_eq_single_of_mem _ (mem_univ _) fun i _ hi ↦ ?_
  have hh : axisD b.side a (sampleBump b.side (1/8) i z) X = 0 :=
    viewSite_other b.side hi (fun x ↦ ballBump b.side (1/8) (x-z)) X
  rw [hh,mul_zero]

theorem pocketMass_d (hl : 1 < b.side/2) (z : Site) (a : Axis b.N)
    (X : Torus b.N) :
    |axisD b.side a (pocketMass b z) X| ≤
      2 * |axisD b.side a (sampleBump b.side (1/8) a.1 z) X| := by
  let n := pocketCount b z
  have hp : 0 < b.density+n X := add_pos_of_pos_of_nonneg b.density_pos (pocketCount_nn z X)
  have hd : Varies b.side a X (fun _ ↦ b.density) 0 := Varies.fixed _
  have hn := (pocketCount_smooth hl z).varies b.side_pos a X
  have he : axisD b.side a (pocketMass b z) X =
      b.density^2 / (b.density + n X)^2 * axisD b.side a n X := by
    have hh : pocketMass b z = fun Y ↦ b.density * n Y * (b.density+n Y)⁻¹ := by
      funext Y; rw [pocketMass,div_eq_mul_inv]
    rw [hh,((hd.times hn).times ((hd.plus hn).recip hp)).value]
    change (0 * n X + b.density * axisD b.side a n X) * (b.density+n X)⁻¹ +
      b.density * n X * (-(0 + axisD b.side a n X) / (b.density + n X)^2) = _
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (sq_pos_of_pos hp)).mpr
    (pow_le_pow_left₀ b.density_pos.le (le_add_of_nonneg_right (pocketCount_nn z X)) _))).trans ?_
  rw [show n = pocketCount b z from rfl,pocketCount_d hl,abs_mul,abs_mul,abs_of_pos zero_lt_two]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two ?_) (abs_nonneg _)
  rw [abs_of_nonneg (show 0 ≤ sampleBump b.side (1/8) a.1 z X from unitCore.nonneg)]
  exact unitCore.le_one

end CoulombBEC
