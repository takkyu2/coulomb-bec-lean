module

public import CoulombBEC.GridBound

/-!
# Fourier cost controlled by cardinality through evaluating the packet at its centers
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ℓ : ℝ} {s : Finset (CubeIndex (gridSize ℓ))}

theorem point_eval (ℓ : ℝ) (c : Wave → ℝ) (z : Site) :
    ∑ p ∈ cellSet ℓ, c p * pairMod z p =
    2 * (trigSum (cellSet ℓ) (kick (0 : Fin 1)) c (place 0 z)).re := by
  simp only [trigSum,Complex.re_sum,Complex.re_ofReal_mul,← kick_neg,character_kick,
    site_place,wave_neg,Complex.conj_re,pairMod,mul_sum,mul_left_comm (2:ℝ)]

theorem grid_subtotal (hl : 1 ≤ ℓ) (s : Finset (CubeIndex (gridSize ℓ))) :
    ∑ p ∈ cellSet ℓ, gridLaw ℓ gridUnit s gridCenter p * (gridUnit * modSum s gridCenter p) ≤
      s.card := by
  let c := gridLaw ℓ gridUnit s gridCenter
  have he : ∑ p ∈ cellSet ℓ, c p * (gridUnit * modSum s gridCenter p) =
      ∑ j ∈ s, gridUnit * (∑ p ∈ cellSet ℓ, c p * pairMod (gridCenter j) p) := by
    simp only [modSum,mul_sum,mul_left_comm gridUnit]
    rw [sum_comm]
  change ∑ p ∈ cellSet ℓ, c p * _ ≤ _
  rw [he]
  refine (sum_le_sum (g := fun _ ↦ (1:ℝ)) (fun j _ ↦ ?_)).trans_eq (by simp)
  rw [point_eval]
  have h := Complex.re_le_norm (gridAmp ℓ gridUnit s gridCenter (0 : Fin 1)
    (place 0 (gridCenter j)))
  have h' := h.trans (grid_amp_le hl s _ _)
  exact (mul_le_of_le_one_right gridUnit_pos.le (by
    change 2 * (gridAmp ℓ gridUnit s gridCenter (0 : Fin 1) _).re ≤ 1
    linarith)).trans gridUnit_le

theorem grid_cost (hl : 1 ≤ ℓ) (s : Finset (CubeIndex (gridSize ℓ))) :
    sampleCost ℓ (cellSet ℓ) (gridLaw ℓ gridUnit s gridCenter) ≤
      (1+cubeEnergy)^2 * (8/ℓ^3 * s.card) := by
  let c := gridLaw ℓ gridUnit s gridCenter
  have hℓ : 0 < ℓ := by linarith
  have hn (p) (hp : p ∈ cellSet ℓ) : 0 ≤ cellLaw ℓ p :=
    ((cube_seed hl).balanced (0 : Fin 1)).weights p hp
  have hh : ∑ p ∈ cellSet ℓ, c p ^ 2 ≤ 8/ℓ^3 * s.card := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (grid_subtotal hl s) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have hx : cellLaw ℓ p ≤ 8/ℓ^3 := (cube_seed hl).cap_offset _
    simp only [c,gridLaw]
    have := hn p hp
    linear_combination (cellLaw ℓ p * (gridUnit * modSum s gridCenter p)^2) * hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hp
  simp only [profileW,weight,inv_pow,one_div,div_inv_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one
    (energy_nonneg _ _)) (add_le_add_right (cube_energy_le hl x y) _) _) (sq_nonneg _)

end CoulombBEC
