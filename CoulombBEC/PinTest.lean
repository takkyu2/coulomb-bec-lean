module

public import CoulombBEC.PaidTests
public import CoulombBEC.HalfTrack
public import CoulombBEC.BlockTail

/-!
# Free paths with a prescribed total displacement, expressed relative to the terminal site
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B C : ℝ} {m : ℕ+} {n T : ℕ} {y : Cell m.val}

def pinnedWeight (ℓ s : ℝ) (y : Cell m.val) (v : Fin T → Cell m.val) :=
  freeTrack ℓ s m v * atom (y - -originTrack v 0)

theorem pinnedWeight_nn (hl : 0 < ℓ) (hs : 0 < s) (y : Cell m.val) (v : Fin T → Cell m.val) :
    0 ≤ pinnedWeight ℓ s y v := mul_nonneg (freeTrack_pos hl hs m v).le (atom_nn _)

theorem pinned_total (ℓ s : ℝ) (T : ℕ) (y : Cell m.val) :
    (𝔼 v : Fin T → Cell m.val, pinnedWeight ℓ s y v) = walkHeat ℓ s m T y :=
  track_end ℓ s m T y

theorem pinned_rewrite (ℓ s : ℝ) (y : Cell m.val) {H G : (Fin T → Cell m.val) → ℝ}
    (he : ∀ x, y = -originTrack x 0 → H x = G (trackSteps x)) :
    (𝔼 x, pinnedWeight ℓ s y x * H x) = pinnedSteps ℓ s T y G := by
  refine Fintype.expect_equiv stepsEquiv _ _ fun x ↦ ?_
  change freeTrack ℓ s m x * atom (y - -originTrack x 0) * H x =
    freeTrack ℓ s m x * (G (trackSteps x) * atom (y - ∑ i, trackSteps x i))
  rw [steps_finish]
  by_cases h : y = -originTrack x 0
  · rw [he x h]; ring
  · rw [atom,ite_eq_right (sub_ne_zero.mpr h)]; ring

theorem SpatialBound.orient {G : Cell m.val → ℝ} (h : SpatialBound ℓ C G)
    (d : Bool) (y : Cell m.val) : SpatialBound ℓ C (fun a ↦ G (orientedAt d y a)) := by
  have he : (𝔼 a, G (orientedAt d y a)^2) = 𝔼 a, G a^2 := by
    cases d
    · exact Fintype.expect_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
    · exact Fintype.expect_equiv (Equiv.neg _) _ _ fun _ ↦ rfl
  simp only [SpatialBound,he]
  exact h

def sampledValue (G : Fin n → Cell m.val → ℝ) (v : Fin (n+1) → Cell m.val) (i : Fin n) :=
  G i (originTrack v i.castSucc.succ)

def tubeProduct (C s : ℝ) (G : Fin n → Cell m.val → ℝ) (d : Bool) (v : Fin (n+1) → Cell m.val) :=
  ∏ i ∈ halfTimes n, (1 + bridgeRate C * s * sampledValue G v (timeOf d i))

theorem Resolved.product_average (h : Resolved ℓ s m (n+1)) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : ((n+1:ℕ):ℝ)*s = τ) (hτ : 0 < τ) (hu : τ ≤ 1)
    (hy : siteRadius ℓ (meshSite y) ≤ B/128) (hc : 0 < C) {G : Fin n → Cell m.val → ℝ}
    (hn : ∀ i a, 0 ≤ G i a) (hg : ∀ i, SpatialBound ℓ C (G i)) (d : Bool) :
    (𝔼 x, pinnedWeight ℓ s y x * tubeProduct C s G d x) ≤
      4 * (pinFactor B τ * walkHeat ℓ s m (n+1) y) := by
  let F := fun i a ↦ G (timeOf d i) (orientedAt d y a)
  obtain ⟨r,hr,hr'⟩ := half_union (n:=n) d
  refine le_trans (le_of_eq ?_) (h.stage_product hl hs ht hτ hu hy hc
    (u:=halfTimes n) (J:=sectionOf d) (G:=F) (fun i _ z ↦ hn _ _) (fun i _ ↦ (hg _).orient d y)
    (fun i _ ↦ card_pos.mp (by rw [section_card]; omega))
    ((section_nested d).strictMonoOn _) hr hr')
  refine pinned_rewrite ℓ s y fun x hx ↦ ?_
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [segmentTest,sampledValue,F,orient_end d x i hx]

end CoulombBEC
