module

public import CoulombBEC.CubePacket
public import CoulombBEC.Sites

/-!
# Scale cancellation in the spatial derivative of the three-dimensional packet
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {N m : ℕ} {ℓ : ℝ}

theorem cube_character (i : Fin N) (X : Torus N) (x : CubeIndex m) :
    character (-kick i (cubeWave m x)) X =
    ∏ a, (conj (fourier 1 (site X i a))) ^ (x a).val := by
  rw [character_neg,character_kick,wave_product,map_prod]
  refine prod_congr rfl fun a _ ↦ ?_
  simp only [cubeWave,one_zsmul,fourier_apply,natCast_zsmul,AddCircle.toCircle_nsmul,
    Circle.coe_pow,map_pow]

theorem seedD_zero (v : CubeIndex m → Wave) (c : CubeIndex m → ℝ) (i : Fin N)
    (a : Axis N) (ha : a.1 ≠ i) (X : Torus N) :
    seedD ℓ v c i a X = 0 := by simp [seedD,component,ha]

theorem cube_slope (hl : 1 ≤ ℓ) (i : Fin N) (X : Torus N) (a : Fin 3) :
    ‖seedD ℓ (cubeWave ⌈ℓ⌉₊) (cubeWeight ⌈ℓ⌉₊) i (i,a) X‖ ≤
      12*π * ‖seedValue (cubeWave ⌈ℓ⌉₊) (cubeWeight ⌈ℓ⌉₊) i X‖ := by
  let z := fun a ↦ conj (fourier 1 (site X i a))
  let g (x : CubeIndex ⌈ℓ⌉₊) := (cubeWeight _ x:ℂ) * ∏ j, z j ^ (x j).val
  have hm : 0 < ⌈ℓ⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hl)
  have hz (j) : ‖z j‖ = 1 := by simp [z]
  have he : seedD ℓ (cubeWave ⌈ℓ⌉₊) (cubeWeight ⌈ℓ⌉₊) i (i,a) X =
      (mesh ℓ:ℂ) * ∑ x, ((x a).val:ℂ) * g x := by
    rw [seedD,mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [cube_character]
    simp only [g,z,component,kick_same,cubeWave,Int.cast_natCast,Complex.ofReal_mul,
      Complex.ofReal_natCast]
    ring
  have hv : seedValue (cubeWave ⌈ℓ⌉₊) (cubeWeight ⌈ℓ⌉₊) i X = ∑ x, g x := by
    simp only [seedValue,g,z,cube_character]
  have hp := mesh_pos (zero_lt_one.trans_le hl)
  rw [he,hv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (cube_deriv hm hz a) hp.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [mesh_ceil hl]) (norm_nonneg _)

theorem cube_log_cost (hl : 1 ≤ ℓ) (i : Fin N) (X : Torus N) :
    ∑ a, ‖seedD ℓ (cubeWave ⌈ℓ⌉₊) (cubeWeight ⌈ℓ⌉₊) i a X‖^2 ≤
      cubeLogCost * ‖seedValue (cubeWave ⌈ℓ⌉₊) (cubeWeight ⌈ℓ⌉₊) i X‖^2 := by
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ i)]
  · refine (sum_le_sum fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) (cube_slope hl i X a) 2).trans_eq ?_
    simp [cubeLogCost,mul_pow,mul_assoc]
  · intro j _ hj
    exact sum_eq_zero fun a _ ↦ by rw [seedD_zero _ _ _ _ hj]; simp

end CoulombBEC
