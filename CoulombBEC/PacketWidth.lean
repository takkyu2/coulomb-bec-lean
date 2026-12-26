module

public import CoulombBEC.Gaussian
public import CoulombBEC.Domain

/-!
# Uniform kinetic cost of a packet after a momentum translation
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology

namespace CoulombBEC

variable {ℓ : ℝ}

def cubePoints (n : ℕ) : Finset Wave :=
  univ.image (fun x : Fin 3 → Fin n ↦ (fun i ↦ (x i : ℤ)))

theorem cubePoints_card (n : ℕ) : (cubePoints n).card = n ^ 3 := by
  have hi : Function.Injective (fun x : Fin 3 → Fin n ↦ (fun i ↦ (x i : ℤ))) := by
    intro x y he
    ext i
    simpa using congrFun he i
  simp [cubePoints,card_image_of_injective _ hi]

theorem partitionZ_lower (hℓ : 0 < ℓ) :
    ℓ ^ 3 * exp (-(12*π^2)) ≤ partitionZ ℓ 1 := by
  have hn := Nat.le_ceil ℓ
  let s := cubePoints ⌈ℓ⌉₊
  have hu : ∑ p ∈ s, heat ℓ 1 p ≤ partitionZ ℓ 1 :=
    (heat_sum hℓ one_pos).summable.sum_le_tsum s (fun _ _ ↦ (heat_pos _ _ _).le)
  refine le_trans ?_ hu
  have hc : (s.card : ℝ) = (⌈ℓ⌉₊ : ℝ)^3 := by simp [s,cubePoints_card]
  calc
    _ ≤ (s.card : ℝ) * exp (-(12*π^2)) := by rw [hc]; gcongr
    _ = ∑ _ ∈ s, exp (-(12*π^2)) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      have hh : energy ℓ (fun i ↦ (x i : ℤ)) ≤ ∑ _ : Fin 3, (2*π)^2 := by
        rw [energy_components]
        refine sum_le_sum fun i _ ↦ ?_
        have hi := (Nat.lt_ceil.mp (x i).isLt).le
        simp only [Int.cast_natCast]
        refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (mesh_pos hℓ).le) ?_ _
        rw [mesh,← mul_div_assoc]
        exact (div_le_iff₀ hℓ).mpr (by rw [mul_comm];gcongr)
      simp at hh
      rw [heat,exp_le_exp]
      nlinarith

theorem gaussian_cost (hℓ : 1 ≤ ℓ) :
    (∑' p, heat ℓ (1/2) p) ≤ 16 * (1 + shellConstant) * exp (12*π^2) * partitionZ ℓ 1 := by
  have hl : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ
  have hh := partitionZ_upper hl (by norm_num : (0:ℝ) < 1/2)
  norm_num at hh
  have hg := partitionZ_lower hl
  rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hg
  apply hh.trans
  have hs := shellConstant_pos
  have hn : 1 ≤ ℓ^3 := one_le_pow₀ hℓ
  calc
    _ ≤ 16 * (1 + shellConstant) * ℓ ^ 3 := by linarith
    _ ≤ _ := by
      rw [mul_assoc _ (exp _), mul_comm (exp _)]
      gcongr

def recenter (c : Wave) : Wave := fun i ↦ c i / 2

theorem recenter_cost (hℓ : 1 ≤ ℓ) (k c : Wave) :
    energy ℓ (k - recenter c) ≤ energy ℓ (c - (k+k)) + 6*π^2 := by
  have hl : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ
  have hm : mesh ℓ ^ 2 ≤ (2*π)^2 :=
    pow_le_pow_left₀ (mesh_pos hl).le (div_le_self (by positivity) hℓ) _
  rw [energy_components,energy_components,
    show 6*π^2 = ∑ _ : Fin 3, 2*π^2 by simp; ring, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add,recenter]
  have h : (c i : ℝ) - 2 * ↑(c i / 2) = ↑(c i % 2) := by
    exact_mod_cast (show c i - 2 * (c i / 2) = c i % 2 by omega)
  have ha := sq_sum_bound (((k i:ℝ) + k i - c i) * mesh ℓ) (↑(c i % 2) * mesh ℓ)
  have hb : ((↑(c i % 2) : ℝ) * mesh ℓ)^2 ≤ (2*π)^2 := by
    rcases Int.emod_two_eq_zero_or_one (c i) with he | he
    · simp [he]; positivity
    · simpa only [he,Int.cast_one,one_mul] using hm
  rw [← h] at ha hb
  nlinarith [sq_nonneg (((c i:ℝ) - (k i + (k i:ℝ))) * mesh ℓ)]

theorem energy_heat (ℓ : ℝ) (q : Wave) :
    energy ℓ q * heat ℓ 1 q ≤ 2 * heat ℓ (1/2) q := by
  have hh := add_one_le_exp (energy ℓ q / 2)
  have he := mul_le_mul_of_nonneg_right
    (show energy ℓ q ≤ 2 * exp (energy ℓ q / 2) by linarith) (heat_pos ℓ 1 q).le
  unfold heat at *
  rw [mul_assoc,← exp_add, show energy ℓ q / 2 + -1 * energy ℓ q =
    -(1/2) * energy ℓ q by ring] at he
  exact he

theorem packet_sq (ℓ s : ℝ) (k c : Wave) :
    packet ℓ s k c ^ 2 = heat ℓ s (c - (k + k)) := by
  rw [sq,packet_mul,sub_self,heat_zero,one_mul]

theorem recentered_width (hℓ : 1 ≤ ℓ) (k : Wave) :
    ∃ C : ℝ, HasSum (fun c ↦ energy ℓ (k - recenter c) * packet ℓ 1 k c ^ 2) C ∧
      C ≤ packetCost * partitionZ ℓ 1 := by
  have hl : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ
  have hu := (Equiv.subRight (k+k)).hasSum_iff.mpr
    (heat_sum hl (by norm_num : (0:ℝ) < 1/2))
  have hs := (hu.mul_left 2).add ((packet_mass hl one_pos k).mul_left (6*π^2))
  have hb (c : Wave) : energy ℓ (k - recenter c) * packet ℓ 1 k c ^ 2 ≤
      2 * heat ℓ (1/2) (c - (k+k)) + (6*π^2) * packet ℓ 1 k c ^ 2 := by
    refine (mul_le_mul_of_nonneg_right (recenter_cost hℓ k c) (sq_nonneg _)).trans ?_
    rw [add_mul,packet_sq]
    exact add_le_add (energy_heat _ _) le_rfl
  have hx := hs.summable.of_nonneg_of_le
    (fun c ↦ mul_nonneg (energy_nonneg ℓ (k - recenter c)) (sq_nonneg (packet ℓ 1 k c))) hb
  refine ⟨_,hx.hasSum,(hx.tsum_le_tsum hb hs.summable).trans (hs.tsum_eq.trans_le ?_)⟩
  unfold packetCost
  have h := gaussian_cost hℓ
  unfold partitionZ at *
  linarith

end CoulombBEC
