module

public import CoulombBEC.ScoreComparison

/-!
# Permutation of initial labels along one directed route
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

structure Relay (α : Type) where
  labels : Finset α
  tag : α
  next : Equiv.Perm α
  member : tag ∈ labels
  support : ∀ i ∉ labels, next i = i
  moving : next tag ≠ tag

namespace Relay

variable {α : Type} (A B : Relay α)

def last := A.next.symm A.tag

theorem next_last : A.next A.last = A.tag := A.next.apply_symm_apply _

theorem last_ne : A.last ≠ A.tag := by
  intro h
  exact A.moving (by rw [← h,A.next_last,h])

theorem last_mem : A.last ∈ A.labels := by
  by_contra h
  exact A.last_ne ((A.support _ h).symm.trans A.next_last)

theorem next_mem {i : α} (hi : i ∈ A.labels) : A.next i ∈ A.labels := by
  by_contra h
  have he := A.next.injective (A.support _ h)
  exact h (he.symm ▸ hi)

theorem prev_mem {i : α} (hi : i ∈ A.labels) : A.next.symm i ∈ A.labels := by
  by_contra h
  exact h (by rw [← A.support _ h,A.next.apply_symm_apply]; exact hi)

variable [DecidableEq α]

def shared := A.labels ∩ B.labels
def affected := A.shared B ∪ (A.shared B).image A.next.symm
def other := if A.tag = B.tag then A.last else B.tag

theorem other_ne : A.other B ≠ A.tag := by
  unfold other
  split
  · exact A.last_ne
  · exact Ne.symm ‹A.tag ≠ B.tag›

theorem affected_iff (i : α) :
    i ∈ A.affected B ↔ i ∈ A.labels ∧ (i ∈ B.labels ∨ A.next i ∈ B.labels) := by
  rw [affected,mem_union,shared,mem_inter,mem_image]
  constructor
  · rintro (⟨hi,hj⟩|⟨k,hk,rfl⟩)
    · exact ⟨hi,Or.inl hj⟩
    exact ⟨A.prev_mem (mem_inter.mp hk).1,Or.inr (by
      rw [A.next.apply_symm_apply]; exact (mem_inter.mp hk).2)⟩
  rintro ⟨hi,hj|hj⟩
  · exact Or.inl ⟨hi,hj⟩
  exact Or.inr ⟨_,mem_inter.mpr ⟨A.next_mem hi,hj⟩,A.next.symm_apply_apply _⟩

theorem common (h : A.tag = B.tag) :
    A.tag ∈ A.affected B ∧ A.last ∈ A.affected B := by
  have he : A.tag ∈ B.labels := h.symm ▸ B.member
  exact ⟨(A.affected_iff B _).mpr ⟨A.member,Or.inl he⟩,
    (A.affected_iff B _).mpr ⟨A.last_mem,Or.inr (by rw [A.next_last]; exact he)⟩⟩

theorem other_mem : A.other B ∈ A.labels ∪ B.labels := by
  unfold other
  split
  · exact mem_union_left _ A.last_mem
  exact mem_union_right _ B.member

theorem affected_bound : (A.affected B).card ≤ 2 * (A.shared B).card :=
  (card_union_le ..).trans ((add_le_add le_rfl card_image_le).trans_eq (two_mul _).symm)

end Relay

end CoulombBEC
