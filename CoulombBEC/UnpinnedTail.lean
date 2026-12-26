module

public import CoulombBEC.BlockTail

/-!
# Control of all dyadic jumps under the unconditioned reference chain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B L : ℝ} {m : ℕ+} {D T : ℕ}

theorem track_block_one (ℓ s : ℝ) (m : ℕ+) (I : TimeRange T) (H : Cell m.val → ℝ) :
    (𝔼 x : Fin T → Cell m.val, freeTrack ℓ s m x *
      H (originTrack x I.r - originTrack x I.l)) =
      (𝔼 z, walkHeat ℓ s m I.block.card z * H z) * (stepMass ℓ s m ^ I.blockᶜ.card) := by
  rw [track_block ℓ s m I (fun z _ ↦ H z),expect_mul]
  refine expect_congr rfl fun z _ ↦ ?_
  rw [← expect_mul,walkHeat_mass]
  ring

theorem free_jump (hl : 0 < ℓ) (hs : 0 < s) (h : T = 2^D) (ht : T*s = τ)
    (hτ : 0 < τ) (hb : 1 ≤ B) (hu : 131072*L*τ ≤ 1) (e : ClockBlock D)
    (ha : Resolved ℓ s m T) :
    (𝔼 x : Fin T → Cell m.val, freeTrack ℓ s m x * jumpAt ℓ B h e x) ≤
      20 * exp (-(L * (e.level+1))) := by
  unfold jumpAt
  rw [track_block_one ℓ s m (e.time h) (fun z ↦ jumpMark ℓ B e.level (meshSite z)),e.card]
  have hw : 0 ≤ stepMass ℓ s m := Finset.expect_nonneg fun _ _ ↦ (siteHeat_pos hl hs _).le
  refine (mul_le_mul (block_tail hl hs h ht hτ hb hu e ha) (ha.small _
    (by rw [card_compl,Fintype.card_fin]; omega)) (pow_nonneg hw _) (by positivity)).trans ?_
  have hp : 0 ≤ (if e.level = 0 then 0 else pinPrice B τ) := by
    unfold pinPrice
    split <;> positivity
  linarith only [exp_le_exp.mpr (neg_le_neg
    (le_add_of_nonneg_right (a:=L*(e.level+1)) hp))]

def inTube (ℓ B : ℝ) (h : T = 2^D) (x : Fin T → Cell m.val) :=
  ∀ e : ClockBlock D, siteRadius ℓ (meshSite
    (originTrack x (e.time h).r - originTrack x (e.time h).l)) ≤ B * tripScale e.level

theorem tube_sieve (ℓ B : ℝ) (h : T = 2^D) (x : Fin T → Cell m.val) :
    1 - flag (inTube ℓ B h x) ≤ ∑ e : ClockBlock D, jumpAt ℓ B h e x := by
  have hh (e) : 0 ≤ jumpAt ℓ B h e x := flag_nn _
  by_cases hu : inTube ℓ B h x
  · rw [flag_yes hu,sub_self]
    exact sum_nonneg fun e _ ↦ hh e
  rw [flag_no hu,sub_zero]
  unfold inTube at hu
  push Not at hu
  obtain ⟨e,he⟩ := hu
  exact le_trans (flag_yes he).ge (single_le_sum (f:=fun i ↦ jumpAt ℓ B h i x)
    (fun i _ ↦ hh i) (mem_univ e))

end CoulombBEC
