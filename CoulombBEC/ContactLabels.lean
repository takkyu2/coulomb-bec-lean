module

public import CoulombBEC.GridReadiness

/-!
# A near-contact condition on two lists ensures all six separations of retained groups
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Pairing

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ} {P : j.Pairing}
    {S : Finset (Fin b.N)} {w : j.Tracks}

def setup (P : j.Pairing) (w : j.Tracks) (hs : S ⊆ P.labels) : j.Transfer where
  env := ⟨P.labels,bringHome P.base w,P.base,P.center⟩
  plan := slicePair P.one.labels P.two.labels S hs
  proposal := P.proposal
  first := P.first
  second := P.second
  reverse := P.reverse
  overlaps := P.one.affected P.two

theorem setup_labels (P : j.Pairing) (w : j.Tracks) (hs : S ⊆ P.labels) :
    (P.setup w hs).env.labels =
      (P.setup w hs).plan.first.labels ∪ (P.setup w hs).plan.second.labels := by
  simp only [setup,slicePair,sliceArm_labels,labels]

structure Contacts (P : j.Pairing) (S : Finset (Fin b.N)) (T : ℝ) : Prop where
  subset : S ⊆ P.labels
  affected : P.one.affected P.two ⊆ S
  cover : ∀ i ∈ P.one.labels, ∀ k ∈ P.two.labels, i ∉ S ∨ k ∉ S →
    ∀ a, (a = P.base i ∨ a = P.first.terminal i) →
    ∀ c, (c = P.base k ∨ c = P.second.terminal k) → j.touch T a c = 0

theorem Contacts.valid (h : P.Contacts S T) (w : j.Tracks) :
    (P.setup w h.subset).Valid T := by
  have hs : P.one.labels ∩ P.two.labels ⊆ S :=
    fun _ hi ↦ h.affected (mem_union_left _ hi)
  have he := P.exchange h.subset h.affected
  refine ⟨rfl,slice_cuts h.subset hs,he,?_⟩
  constructor <;> intro i hi k hk
  · rw [j.touch_flip]
    exact h.cover k (mem_sdiff.mp hk).1 i (mem_sdiff.mp hi).1
      (Or.inl (mem_sdiff.mp hk).2) _ (Or.inl rfl) _ (Or.inl rfl)
  · exact h.cover i (mem_sdiff.mp hi).1 k (mem_sdiff.mp hk).1
      (Or.inr (mem_sdiff.mp hk).2) _ (Or.inl rfl) _ (Or.inl rfl)
  · exact h.cover i (mem_sdiff.mp hi).1 k (mem_sdiff.mp hk).1
      (Or.inl (mem_sdiff.mp hi).2) _ (Or.inl rfl) _ (Or.inl rfl)
  · rw [j.touch_flip]
    exact h.cover k (mem_sdiff.mp hk).1 i (mem_sdiff.mp hi).1
      (Or.inl (mem_sdiff.mp hk).2) _ (Or.inr rfl) _ (Or.inl (he.fixed₁ _ hi).2.1)
  · exact h.cover i (mem_sdiff.mp hi).1 k (mem_sdiff.mp hk).1
      (Or.inr (mem_sdiff.mp hk).2) _ (Or.inl (he.fixed₂ _ hi).2.1) _ (Or.inr rfl)
  exact h.cover i (mem_sdiff.mp hi).1 k (mem_sdiff.mp hk).1
    (Or.inl (mem_sdiff.mp hi).2) _ (Or.inr (he.kept₁ _ hi).2.1.symm)
      _ (Or.inr (he.kept₂ _ hk).2.1.symm)

theorem exterior (P : j.Pairing) (w : j.Tracks) (hs : S ⊆ P.labels) :
    (P.setup w hs).ExteriorOK w := by
  refine ⟨rfl,⟨?_,?_⟩,⟨?_,?_⟩,P.combined_outside⟩
  · exact fun i hi ↦ (P.changed_outside P.one P.a P.z).1 i
      (fun hm ↦ hi (mem_union_left _ hm))
  · exact fun i hi ↦ (P.changed_outside P.one P.a P.z).2 i
      (fun hm ↦ hi (mem_union_left _ hm))
  · exact fun i hi ↦ (P.changed_outside P.two P.c P.w).1 i
      (fun hm ↦ hi (mem_union_right _ hm))
  exact fun i hi ↦ (P.changed_outside P.two P.c P.w).2 i
    (fun hm ↦ hi (mem_union_right _ hm))

end PathGrid.Pairing

end CoulombBEC
