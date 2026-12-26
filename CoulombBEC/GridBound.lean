module

public import CoulombBEC.CellGrid
public import CoulombBEC.GridPacket

/-!
# Bounded packet amplitude for an arbitrary subset of a dense regular grid
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N m : ℕ} {ℓ : ℝ}

def gridSize (ℓ : ℝ) := 128 * ⌈ℓ⌉₊
def gridUnit : ℝ := 1 / (32 * 256 ^ 3)

theorem gridUnit_pos : 0 < gridUnit := by unfold gridUnit; positivity
theorem gridUnit_le : gridUnit ≤ 1 := by norm_num [gridUnit]

theorem grid_all (hm : ⌈ℓ⌉₊ ≤ m) (i : Fin N) (X : Torus N) (a : ℝ)
    (h0 : (0:Wave) ∈ cellSet ℓ) :
    gridAmp ℓ a univ (gridCenter (m := m)) i X =
      Complex.ofReal (cellLaw ℓ 0 * (a * ((m:ℝ)^3 * 2))) := by
  unfold gridAmp trigSum
  rw [sum_eq_single_of_mem 0 h0]
  · simp only [gridLaw,modSum,pairMod,wave_zero,Complex.one_re,mul_one,sum_const,
      card_univ,grid_card,nsmul_eq_mul,Nat.cast_pow,kick_zero,neg_zero,character_zero]
  · intro p hp hp'
    have hz : modSum univ (gridCenter (m := m)) p = 0 := by
      simp only [modSum,pairMod,← mul_sum,← Complex.re_sum,grid_cancel hm p hp hp',
        Complex.zero_re,mul_zero]
    rw [gridLaw,hz,mul_zero,mul_zero,Complex.ofReal_zero,zero_mul]

theorem grid_amp_le (hl : 1 ≤ ℓ) (s : Finset (CubeIndex (gridSize ℓ))) (i : Fin N) (X : Torus N) :
    ‖gridAmp ℓ gridUnit s gridCenter i X‖ ≤ 1/2 := by
  have he : (0:Wave) ∈ cellSet ℓ := by
    have hn : 0 < ⌈ℓ⌉₊ := Nat.ceil_pos.mpr (by linarith)
    let x : CubeIndex ⌈ℓ⌉₊ := fun _ ↦ ⟨0,hn⟩
    exact mem_image.mpr ⟨(x,x),mem_univ _,sub_self _⟩
  have hh : ⌈ℓ⌉₊ ≤ gridSize ℓ := by unfold gridSize; omega
  have hc : (gridSize ℓ : ℝ) ≤ 256 * ℓ := by
    rw [gridSize,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ ℓ)]
  have ht : ‖gridAmp ℓ gridUnit s gridCenter i X‖ ≤
      ‖gridAmp ℓ gridUnit univ (gridCenter (m := gridSize ℓ)) i X‖ := by
    rw [grid_norm ℓ gridUnit_pos.le,grid_norm ℓ gridUnit_pos.le]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ ↦ pairAmp_nn _ _ _ _)) gridUnit_pos.le
  have h0 : 0 ≤ cellLaw ℓ 0 := ((cube_seed hl).balanced i).weights 0 he
  have := gridUnit_pos
  refine ht.trans ?_
  rw [grid_all hh i X _ he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul ((cube_seed hl).cap_offset 0)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (Nat.cast_nonneg _) hc 3) (by norm_num : (0:ℝ) ≤ 2)) gridUnit_pos.le)
    (by positivity) (by positivity)) ?_
  have hl' : 0 < ℓ := by linarith
  unfold gridUnit
  field_simp
  norm_num

end CoulombBEC
