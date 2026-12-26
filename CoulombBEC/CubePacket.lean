module

public import CoulombBEC.GeometricPacket
public import CoulombBEC.OffsetDerivative

/-!
# Three-dimensional product of geometric packets at unit physical scale
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

abbrev CubeIndex (m : ℕ) := Fin 3 → Fin m

def cubeWave (m : ℕ) (x : CubeIndex m) : Wave := fun i ↦ (x i : ℤ)
def cubeWeight (m : ℕ) (x : CubeIndex m) := ∏ i, packetCoeff m (x i)
def cubeEnergy := 3 * (2*π)^2
def cubeLogCost := 3 * (12*π)^2

variable {m : ℕ} {ℓ : ℝ}

theorem cube_deriv (hm : 0 < m) {z : Fin 3 → ℂ} (hz : ∀ i, ‖z i‖ = 1) (a : Fin 3) :
    ‖∑ x : CubeIndex m, ((x a).val:ℂ) *
      ((cubeWeight m x:ℂ) * ∏ i, z i ^ (x i).val)‖ ≤
    3*m * ‖∑ x : CubeIndex m, (cubeWeight m x:ℂ) * ∏ i, z i ^ (x i).val‖ := by
  let g (i : Fin 3) (k : Fin m) := (packetCoeff m k:ℂ) * z i ^ k.val
  let f (i : Fin 3) (k : Fin m) := (if i = a then (k.val:ℂ) else 1) * g i k
  have he : ∏ i, ∑ k, f i k = ∑ x : CubeIndex m, ((x a).val:ℂ) *
      ((cubeWeight m x:ℂ) * ∏ i, z i ^ (x i).val) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [f,g,prod_mul_distrib,cubeWeight,Complex.ofReal_prod]
    rw [prod_ite_eq' univ a (fun i ↦ ((x i).val:ℂ)),ite_eq_left (mem_univ _)]
  have he' : ∏ i, ∑ k, g i k =
      ∑ x : CubeIndex m, (cubeWeight m x:ℂ) * ∏ i, z i ^ (x i).val := by
    rw [Fintype.prod_sum]
    simp only [g,prod_mul_distrib,cubeWeight,Complex.ofReal_prod]
  have hr : (∏ i ∈ univ.erase a, ∑ k, f i k) = ∏ i ∈ univ.erase a, ∑ k, g i k :=
    prod_congr rfl fun i hi ↦ by simp [f,(mem_erase.mp hi).1]
  rw [← he,← he',← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase univ
    (fun i ↦ ∑ k, g i k) (mem_univ a),hr,norm_mul,norm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa [f,g] using packetCoeff_deriv hm (hz a)

theorem mesh_ceil (hl : 1 ≤ ℓ) : (⌈ℓ⌉₊ : ℝ) * mesh ℓ ≤ 4*π := by
  have hℓ := zero_lt_one.trans_le hl
  have hn := Nat.ceil_lt_add_one hℓ.le
  rw [mesh,← mul_div_assoc,div_le_iff₀ hℓ]
  nlinarith [pi_pos]

theorem cube_energy_le (hl : 1 ≤ ℓ) (x y : CubeIndex ⌈ℓ⌉₊) :
    energy ℓ (cubeWave _ x - cubeWave _ y) ≤ cubeEnergy := by
  have hℓ := zero_lt_one.trans_le hl
  have he (i : Fin 3) : |(((cubeWave _ x - cubeWave _ y) i:ℤ):ℝ) * mesh ℓ| ≤ 2*π := by
    rw [abs_mul,abs_of_pos (mesh_pos hℓ),mesh,← mul_div_assoc,div_le_iff₀ hℓ,mul_comm _ ℓ]
    apply mul_le_mul_of_nonneg_right _ (mul_pos (by norm_num) pi_pos).le
    simp only [Pi.sub_apply,cubeWave,Int.cast_sub,Int.cast_natCast]
    have hx := Nat.lt_ceil.mp (x i).isLt
    have hy := Nat.lt_ceil.mp (y i).isLt
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x i).val,
      Nat.cast_nonneg (α := ℝ) (y i).val]
  rw [energy_components]
  refine (sum_le_sum (s := univ) fun i _ ↦ (sq_le_sq.mpr
    ((he i).trans (le_abs_self _)))).trans_eq ?_
  simp [cubeEnergy]

theorem cube_seed (hl : 1 ≤ ℓ) :
    Seed ℓ (8/ℓ^3) cubeEnergy (cubeWave ⌈ℓ⌉₊) (cubeWeight ⌈ℓ⌉₊) := by
  have hℓ := zero_lt_one.trans_le hl
  have hm : 0 < ⌈ℓ⌉₊ := Nat.ceil_pos.mpr hℓ
  refine ⟨?_,?_,?_,?_,cube_energy_le hl⟩
  · intro x y he
    ext i
    simpa [cubeWave] using congrFun he i
  · exact fun x ↦ prod_nonneg fun i _ ↦ (packetCoeff_bound hm (x i)).1
  · have he := Fintype.prod_sum (fun (_ : Fin 3) (k : Fin ⌈ℓ⌉₊) ↦ packetCoeff _ k)
    simpa [packetCoeff_total hm,cubeWeight] using he.symm
  · intro x
    refine (prod_le_prod₀ (s := univ) (fun i _ ↦ (packetCoeff_bound hm (x i)).1)
      (fun i _ ↦ (packetCoeff_bound hm (x i)).2)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin,div_pow]
    norm_num
    gcongr
    exact Nat.le_ceil _

end CoulombBEC
