module

public import CoulombBEC.ScoreComparison

/-!
# Cutting two finite lists at a common set of singled-out labels
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

variable {α : Type} [DecidableEq α]

def sliceArm (I J S : Finset α) : Arm α where
  kept := I \ S
  alone := I ∩ S
  fixed := J \ I

theorem sliceArm_labels (I J S : Finset α) : (sliceArm I J S).labels = I := by
  unfold Arm.labels sliceArm
  exact sdiff_union_inter ..

def slicePair (I J S : Finset α) (hs : S ⊆ I ∪ J) : SelectionPair α where
  first := sliceArm I J S
  second := sliceArm J I S
  all := I ∪ J
  alone := S
  side₁ := by
    simp only [sliceArm,union_assoc,sdiff_union_inter]
    ext i
    simp
    tauto
  side₂ := by
    simp only [sliceArm,union_assoc,sdiff_union_inter]
    ext i
    simp
  whole := by
    ext i
    have hi := @hs i
    simp only [sliceArm,mem_sdiff,mem_union] at *
    tauto

namespace PathGrid

variable {b : Box} {I J S : Finset (Fin b.N)}

theorem slice_groups (I J S : Finset (Fin b.N)) : Groups (J \ I) (I \ S) (I ∩ S) := by
  constructor <;> rw [Finset.disjoint_left] <;> intro i <;> simp <;> tauto

theorem slice_cuts (hs : S ⊆ I ∪ J) (hi : I ∩ J ⊆ S) : Cuts (slicePair I J S hs) := by
  refine ⟨slice_groups _ _ _,slice_groups _ _ _,⟨?_,?_⟩,?_,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro i
    have hx := @hi i
    simp only [slicePair,sliceArm,mem_sdiff,mem_inter] at *
    tauto
  · rw [Finset.disjoint_left]
    intro i
    simp only [slicePair,sliceArm,mem_sdiff,mem_union]
    tauto
  · ext i
    have hx := @hs i
    simp only [slicePair,sliceArm,mem_inter,mem_union] at *
    tauto
  · intro i
    have hx := @hs i
    simp only [slicePair,sliceArm,mem_sdiff,mem_inter,mem_union] at *
    tauto
  intro i
  have hx := @hs i
  simp only [slicePair,sliceArm,mem_sdiff,mem_inter,mem_union] at *
  tauto

end PathGrid

end CoulombBEC
