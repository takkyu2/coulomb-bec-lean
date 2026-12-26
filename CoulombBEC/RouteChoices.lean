module

public import CoulombBEC.TwoRelayFlux

/-!
# Injective choices along a directed list with one distinguished tag
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

structure Seats (α : Type) (m : ℕ) where
  tag : α
  pool : Fin m → Finset α
  exclude : ∀ i, tag ∉ pool i
  distinct : ∀ i k, ∀ a ∈ pool i, a ∈ pool k → i = k

namespace Seats

variable {α : Type} {m : ℕ} (R : Seats α m)

abbrev Pick := ∀ i, ↥(R.pool i)
def take (r : R.Pick) (i : Fin m) : α := r i
def entries (r : R.Pick) : Fin (m+1) → α := Fin.cons (α:=fun _ ↦ α) R.tag (R.take r)

theorem belongs (r : R.Pick) (i : Fin m) : R.take r i ∈ R.pool i := (r i).property

theorem other (r : R.Pick) (i : Fin m) : R.take r i ≠ R.tag := by
  intro he
  exact R.exclude i (he ▸ R.belongs r i)

theorem at_zero (r : R.Pick) : R.entries r 0 = R.tag := by simp [entries]

theorem at_succ (r : R.Pick) (i : Fin m) : R.entries r i.succ = R.take r i := by simp [entries]

theorem inject (r : R.Pick) : Function.Injective (R.entries r) := by
  intro i k
  induction i using Fin.cases <;> induction k using Fin.cases
  · exact fun _ ↦ rfl
  · simp only [at_zero,at_succ]
    exact fun h ↦ False.elim (R.other r _ h.symm)
  · simp only [at_zero,at_succ]
    exact fun h ↦ False.elim (R.other r _ h)
  rename_i i k
  rw [at_succ,at_succ]
  exact fun h ↦ congrArg Fin.succ
    (R.distinct i k _ (R.belongs r i) (h.symm ▸ R.belongs r k))

def shift (r : R.Pick) : Equiv.Perm α := by
  classical
  exact (finRotate (m+1)).extendDomain (Equiv.ofInjective _ (R.inject r))

theorem rotates (r : R.Pick) (i : Fin (m+1)) :
    R.shift r (R.entries r i) = R.entries r (finRotate (m+1) i) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image (finRotate (m+1)) (Equiv.ofInjective _ (R.inject r)) i

theorem next_entry (r : R.Pick) (i : Fin m) :
    R.shift r (R.entries r i.castSucc) = R.take r i := by
  rw [rotates,show finRotate (m+1) i.castSucc = i.succ from finRotate_of_lt i.isLt,at_succ]

theorem next_last (r : R.Pick) :
    R.shift r (R.entries r (Fin.last m)) = R.tag := by rw [rotates,finRotate_last,at_zero]

theorem shift_fix (r : R.Pick) {i : α} (h : i ∉ Set.range (R.entries r)) :
    R.shift r i = i := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype (finRotate (m+1))
    (Equiv.ofInjective _ (R.inject r)) h

variable [DecidableEq α] [NeZero m]

def relay (r : R.Pick) : Relay α where
  tag := R.tag
  labels := univ.image (R.entries r)
  next := R.shift r
  member := mem_image.mpr ⟨0,mem_univ _,R.at_zero r⟩
  support i hi := R.shift_fix r (fun ⟨k,hk⟩ ↦ hi (mem_image.mpr ⟨k,mem_univ _,hk⟩))
  moving := by
    have hn := R.next_entry r 0
    rw [Fin.castSucc_zero,at_zero] at hn
    rw [hn]
    exact R.other r _

theorem mem_iff (r : R.Pick) (i : α) : i ∈ (R.relay r).labels ↔ ∃ k, R.entries r k = i := by
  simp only [relay,mem_image,mem_univ,true_and]

theorem contains (r : R.Pick) (k : Fin m) : R.take r k ∈ (R.relay r).labels :=
  (R.mem_iff ..).mpr ⟨_,R.at_succ r k⟩

theorem last_entry (r : R.Pick) : (R.relay r).last = R.entries r (Fin.last m) :=
  (R.relay r).next.injective (((R.relay r).next_last).trans (R.next_last r).symm)

theorem prod_labels (r : R.Pick) (f : α → ℝ) :
    (∏ i ∈ (R.relay r).labels, f i) = f R.tag * ∏ k, f (R.take r k) := by
  change (∏ i ∈ univ.image (R.entries r), f i) = _
  rw [prod_image (R.inject r).injOn,Fin.prod_univ_succ,at_zero]
  simp only [at_succ]

end Seats

end CoulombBEC
