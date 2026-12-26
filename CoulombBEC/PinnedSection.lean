module

public import CoulombBEC.PinTest

/-!
# One-time marginals by conditioning on the longer half of a bridge
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B C : ℝ} {m : ℕ+} {n T : ℕ} {y : Cell m.val}

theorem pinned_atom (ℓ s : ℝ) (y : Cell m.val) (i : Fin n) (d : Bool)
    (G : Cell m.val → ℝ) :
    (𝔼 x, pinnedWeight ℓ s y x * G (originTrack x (timeOf d i).castSucc.succ)) =
      pinnedSteps ℓ s (n+1) y
        (fun x ↦ G (orientedAt d y (∑ k ∈ sectionOf d i, x k))) :=
  pinned_rewrite ℓ s y fun x hx ↦ congrArg G (orient_end d x i hx).symm

theorem pin_selected (ℓ s : ℝ) (T : ℕ) (r : Finset (Fin T)) (y : Cell m.val)
    (G : Cell m.val → ℝ) :
    pinnedSteps ℓ s T y (fun x ↦ G (∑ k ∈ r, x k)) =
      𝔼 z, walkHeat ℓ s m r.card z * (G z * walkHeat ℓ s m rᶜ.card (y-z)) := by
  unfold pinnedSteps stepAvg
  rw [walk_both _ r (fun a b ↦ G a * atom (y-b))]
  refine expect_congr rfl fun z _ ↦ ?_
  simp only [← sub_sub,← mul_assoc,atom_pick]
  exact mul_right_comm _ _ _

theorem Resolved.test_section (h : Resolved ℓ s m (n+1)) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : ((n+1:ℕ):ℝ)*s = τ) (hτ : 0 < τ) (hu : τ ≤ 1)
    (hy : siteRadius ℓ (meshSite y) ≤ B/128) {G : Cell m.val → ℝ} (hg : ∀ a, 0 ≤ G a)
    {i : Fin n} (hi : i ∈ halfTimes n) (d : Bool) :
    (𝔼 x, pinnedWeight ℓ s y x * G (originTrack x (timeOf d i).castSucc.succ)) ≤
      (𝔼 a, walkHeat ℓ s m (i.val+1) a * G (orientedAt d y a)) *
        (pinFactor B τ * walkHeat ℓ s m (n+1) y) := by
  rw [pinned_atom ℓ s y i d G,
    pin_selected ℓ s _ _ _ (fun a ↦ G (orientedAt d y a)),card_compl,
    Fintype.card_fin,section_card,expect_mul]
  have hv := (mem_filter.mp hi).2
  have hp := zero_lt_one.trans_le hl
  refine expect_le_expect fun a _ ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (walkHeat_nn hp hs _ _ _) (hg _))
  refine (h.pin hl hs ht hτ hu hy (Nat.sub_le ..) (by omega) _).trans ?_
  unfold pinFactor
  linarith only [mul_nonneg (mul_pos bridgePrice_pos (exp_pos (pinPrice B τ))).le
    (walkHeat_nn hp hs m (n+1) y)]

end CoulombBEC
