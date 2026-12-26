module

public import CoulombBEC.StableDenominator

/-!
# Label coincidences in aligned layers, including the predecessor of a shared tag
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Seats

variable {α : Type} {m : ℕ} {R T : Seats α m}

structure Aligned (R T : Seats α m) : Prop where
  tag₁ : ∀ i, R.tag ∉ T.pool i
  tag₂ : ∀ i, T.tag ∉ R.pool i
  layer : ∀ i k, ∀ a ∈ R.pool i, a ∈ T.pool k → i = k

theorem Aligned.symm (h : R.Aligned T) : T.Aligned R :=
  ⟨h.tag₂,h.tag₁,fun _ _ _ hi hk ↦ (h.layer _ _ _ hk hi).symm⟩

theorem self_aligned (R : Seats α m) : R.Aligned R := ⟨R.exclude,R.exclude,R.distinct⟩

def previous (i : Fin m) : Fin m := ⟨i.val-1,by omega⟩
def finalSlot (m : ℕ) [NeZero m] : Fin m := ⟨m-1,by have := NeZero.pos m; omega⟩
def enlarged (H : Finset (Fin m)) := H ∪ H.image previous

theorem enlarged_card (H : Finset (Fin m)) : (enlarged H).card ≤ 2*H.card :=
  (card_union_le _ _).trans ((add_le_add le_rfl card_image_le).trans_eq (two_mul _).symm)

variable [DecidableEq α] [NeZero m] {r : R.Pick} {s : T.Pick} {i : Fin m} {a : α}

def mandatory (R T : Seats α m) : Finset (Fin m) :=
  if R.tag = T.tag then {finalSlot m} else ∅

def hits (R T : Seats α m) (r : R.Pick) (s : T.Pick) :=
  univ.filter fun i ↦ R.take r i = T.take s i

omit [NeZero m] in
theorem mem_hits : i ∈ R.hits T r s ↔ R.take r i = T.take s i := by simp [hits]

theorem Aligned.tag (h : R.Aligned T) (ha : R.tag ∈ (T.relay s).labels) :
    R.tag = T.tag := by
  obtain ⟨k,hk⟩ := (T.mem_iff ..).mp ha
  induction k using Fin.cases
  · exact hk.symm.trans (T.at_zero _)
  rename_i i
  rw [T.at_succ] at hk
  exact False.elim (h.tag₁ i (hk ▸ T.belongs s i))

theorem Aligned.unique (h : R.Aligned T) (ha : a ∈ R.pool i) (hh : a ∈ (T.relay s).labels) :
    T.take s i = a := by
  obtain ⟨k,hk⟩ := (T.mem_iff ..).mp hh
  induction k using Fin.cases
  · rw [T.at_zero] at hk
    exact False.elim (h.tag₂ i (hk.symm ▸ ha))
  rename_i k
  rw [T.at_succ] at hk
  have he := h.layer i k a ha (hk ▸ T.belongs s k)
  rwa [he]

theorem Aligned.touch (h : R.Aligned T) (hh : R.take r i ∈ (T.relay s).labels) :
    i ∈ R.hits T r s := mem_hits.mpr (h.unique (R.belongs r i) hh).symm

theorem last_take (R : Seats α m) (r : R.Pick) :
    (R.relay r).last = R.take r (finalSlot m) := by
  rw [last_entry,← R.at_succ]
  congr 1
  ext
  simp only [finalSlot,Fin.val_succ,Fin.val_last]
  have := NeZero.pos m
  omega

theorem prev_take (R : Seats α m) (r : R.Pick) (i : Fin m) (hi : i ≠ 0) :
    (R.relay r).next (R.take r (previous i)) = R.take r i := by
  have hn : i.val ≠ 0 := fun he ↦ hi (Fin.ext he)
  have he : (previous i).succ = i.castSucc := Fin.ext (by simp [previous]; omega)
  rw [← R.at_succ,he]
  exact R.next_entry r _

end Seats

namespace Seats

variable {α : Type} {m : ℕ} [DecidableEq α] [NeZero m] {R T : Seats α m}
    {r : R.Pick} {s : T.Pick} {i : Fin m}

omit [DecidableEq α] [NeZero m] in
theorem take_inj (R : Seats α m) (r : R.Pick) : Function.Injective (R.take r) :=
  fun _ _ he ↦ R.distinct _ _ _ (R.belongs r _) (he.symm ▸ R.belongs r _)

theorem Aligned.accounted (h : R.Aligned T)
    (ha : R.take r i ∈ (R.relay r).affected (T.relay s)) :
    i ∈ R.mandatory T ∨ i ∈ enlarged (R.hits T r s) := by
  obtain ⟨_,hn|hn⟩ := ((R.relay r).affected_iff _ _).mp ha
  · exact Or.inr (mem_union_left _ (h.touch hn))
  obtain ⟨k,hk⟩ := (R.mem_iff ..).mp ((R.relay r).next_mem (R.contains r i))
  induction k using Fin.cases
  · rw [at_zero] at hk
    have hg := h.tag (hk.symm ▸ hn)
    have he : i = finalSlot m := R.take_inj r ((R.relay r).next.injective
      (by rw [← R.last_take,(R.relay r).next_last]; exact hk.symm))
    exact Or.inl (by simp [mandatory,hg,he])
  rename_i k
  rw [at_succ] at hk
  have hk' : k ≠ 0 := by
    intro he
    subst k
    have hb := R.next_entry r 0
    rw [Fin.castSucc_zero,at_zero] at hb
    exact R.other r i ((R.shift r).injective (hk.symm.trans hb.symm))
  have he := R.take_inj r ((R.relay r).next.injective ((R.prev_take r k hk').trans hk))
  exact Or.inr (mem_union_right _ (mem_image.mpr ⟨k,h.touch (hk.symm ▸ hn),he⟩))

theorem Aligned.immaterial (h : R.Aligned T) (hg : R.tag ≠ T.tag)
    (he : R.hits T r s = ∅) : (R.relay r).affected (T.relay s) = ∅ := by
  have hs : (R.relay r).shared (T.relay s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hr,ht⟩ := mem_inter.mp ha
    obtain ⟨k,rfl⟩ := (R.mem_iff ..).mp hr
    induction k using Fin.cases
    · rw [R.at_zero] at ht
      exact hg (h.tag ht)
    rw [R.at_succ] at ht
    simpa [he] using h.touch ht
  simp only [Relay.affected,hs,image_empty,union_empty]

end Seats

end CoulombBEC
