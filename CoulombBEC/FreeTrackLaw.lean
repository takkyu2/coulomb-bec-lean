module

public import CoulombBEC.PartialWalk
public import CoulombBEC.TrackSteps

/-!
# Sum and bridge laws on an arbitrary dyadic time block
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {m : ℕ+} {T : ℕ} {ℓ s : ℝ}

def gridHeat (ℓ s : ℝ) (m : ℕ+) (a : Cell m.val) := siteHeat ℓ s (meshSite a)
def walkHeat (ℓ s : ℝ) (m : ℕ+) (n : ℕ) := finiteWalk (gridHeat ℓ s m) n

theorem gridHeat_pos (hl : 0 < ℓ) (hs : 0 < s) (m : ℕ+) (a : Cell m.val) :
    0 < gridHeat ℓ s m a := siteHeat_pos hl hs _

theorem walkHeat_nn (hl : 0 < ℓ) (hs : 0 < s) (m : ℕ+) (n : ℕ) (a : Cell m.val) :
    0 ≤ walkHeat ℓ s m n a := walk_nn (fun x ↦ (gridHeat_pos hl hs m x).le) _ _

theorem walkHeat_mass (ℓ s : ℝ) (m : ℕ+) (n : ℕ) :
    (𝔼 a, walkHeat ℓ s m n a) = stepMass ℓ s m ^ n :=
  walk_mass (gridHeat ℓ s m) n

theorem track_end (ℓ s : ℝ) (m : ℕ+) (T : ℕ) (z : Cell m.val) :
    (𝔼 x : Fin T → Cell m.val, freeTrack ℓ s m x * atom (z - -originTrack x 0)) =
      walkHeat ℓ s m T z := by
  have h := walk_selected (gridHeat ℓ s m) (univ : Finset (Fin T)) (fun w ↦ atom (z-w))
  rw [card_univ,Fintype.card_fin,atom_pick] at h
  rw [← show finiteWalk (gridHeat ℓ s m) T z = walkHeat ℓ s m T z from rfl,← h]
  refine Fintype.expect_equiv stepsEquiv _ _ fun x ↦ ?_
  rw [← steps_finish]
  rfl

theorem track_block (ℓ s : ℝ) (m : ℕ+) (I : TimeRange T) (H : Cell m.val → Cell m.val → ℝ) :
    (𝔼 x : Fin T → Cell m.val, freeTrack ℓ s m x *
      H (originTrack x I.r - originTrack x I.l) (-originTrack x 0)) =
      𝔼 z, walkHeat ℓ s m I.block.card z *
        𝔼 a, walkHeat ℓ s m I.blockᶜ.card a * H z (z+a) := by
  unfold walkHeat
  rw [← walk_both]
  refine Fintype.expect_equiv stepsEquiv _ _ fun x ↦ ?_
  rw [← steps_finish,← I.step_sum]
  rfl

theorem track_bridge (ℓ s : ℝ) (m : ℕ+) (I : TimeRange T)
    (y : Cell m.val) (H : Cell m.val → ℝ) :
    (𝔼 x : Fin T → Cell m.val, freeTrack ℓ s m x *
      (H (originTrack x I.r - originTrack x I.l) * atom (y - -originTrack x 0))) =
      𝔼 z, walkHeat ℓ s m I.block.card z * (H z * walkHeat ℓ s m I.blockᶜ.card (y-z)) := by
  rw [track_block ℓ s m I (fun z u ↦ H z * atom (y-u))]
  refine expect_congr rfl fun z _ ↦ ?_
  simp only [← sub_sub,← mul_assoc]
  rw [atom_pick]
  ring

end CoulombBEC
