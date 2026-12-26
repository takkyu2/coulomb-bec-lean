module

public import CoulombBEC.PinningCost
public import CoulombBEC.BlockTail

/-!
# Cost of a dyadic jump for the free bridge, with cancellation of the endpoint exponential
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B L : ℝ} {m : ℕ+} {D T : ℕ}

theorem ClockBlock.entire (e : ClockBlock D) (h : T = 2^D) (he : e.level = 0) :
    (e.time h).l = 0 ∧ (e.time h).r = Fin.last T := by
  have hp : e.2.val = 0 := by
    have hi : e.2.val < 2^e.level := e.2.isLt
    rw [he,pow_zero] at hi
    omega
  have hs : e.steps = T := by rw [steps,he,Nat.sub_zero,h]
  constructor
  · apply Fin.ext
    change e.2.val*e.steps = 0
    rw [hp,zero_mul]
  · apply Fin.ext
    change (e.2.val+1)*e.steps = T
    rw [hp,hs,zero_add,one_mul]

theorem pinned_jump (hl : 1 ≤ ℓ) (hs : 0 < s) (h : T = 2^D) (ht : T*s = τ)
    (hτ : 0 < τ) (ht' : τ ≤ 1) (hb : 1 ≤ B) (hu : 131072*L*τ ≤ 1) (e : ClockBlock D)
    (ha : Resolved ℓ s m T) {y : Cell m.val} (hy : siteRadius ℓ (meshSite y) ≤ B/128) :
    (𝔼 x : Fin T → Cell m.val, freeTrack ℓ s m x *
      (jumpAt ℓ B h e x * atom (y - -originTrack x 0))) ≤
      10 * exp (-(L*(e.level+1))) * bridgePrice * walkHeat ℓ s m T y := by
  have hl' := zero_lt_one.trans_le hl
  have hp := walkHeat_nn hl' hs m T y
  have hq := bridgePrice_pos
  by_cases he : e.level = 0
  · obtain ⟨h₁,h₂⟩ := e.entire h he
    have hz (x : Fin T → Cell m.val) :
        jumpAt ℓ B h e x * atom (y - -originTrack x 0) = 0 := by
      by_cases hn : y - -originTrack x 0 = 0
      · have hu' : B * tripScale e.level = B/128 := by rw [he]; simp [tripScale,div_eq_mul_inv]
        rw [jumpAt,h₁,h₂,jumpMark,hu']
        have hx : originTrack x (Fin.last T) = 0 := by simp [originTrack]
        rw [hx,zero_sub,← sub_eq_zero.mp hn,flag_no (not_lt.mpr hy),zero_mul]
      · rw [atom,ite_eq_right hn,mul_zero]
    simp_rw [hz,mul_zero]
    rw [show (𝔼 _x : Fin T → Cell m.val, (0:ℝ)) = 0 by simp]
    positivity
  unfold jumpAt
  rw [track_bridge ℓ s m (e.time h) y (fun z ↦ jumpMark ℓ B e.level (meshSite z)),
    card_compl,Fintype.card_fin,e.card]
  have hh := e.proper h he
  have hk : T ≤ 2*(T-e.steps) := by omega
  have hd := block_tail hl' hs h ht hτ hb hu e ha
  rw [ite_eq_right he] at hd
  refine le_trans (b:=(𝔼 a : Cell m.val, walkHeat ℓ s m e.steps a *
    jumpMark ℓ B e.level (meshSite a)) *
      (bridgePrice * exp (pinPrice B τ) * walkHeat ℓ s m T y)) ?_ ?_
  · rw [expect_mul]
    refine expect_le_expect fun x _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha.pin hl hs ht hτ ht' hy (Nat.sub_le ..) hk _)
      (mul_nonneg (walkHeat_nn hl' hs _ _ _) (flag_nn _))
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
  rw [neg_add,exp_add,exp_neg (pinPrice B τ)]
  field_simp

end CoulombBEC
