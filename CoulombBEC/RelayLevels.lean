module

public import CoulombBEC.PairingCost

/-!
# A single longitudinal coordinate on both sets of selected labels
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Seats

variable {α : Type} [DecidableEq α] {m : ℕ} [NeZero m] {R T : Seats α m}
    {r : R.Pick} {s : T.Pick} {l : α → ℕ}

structure Ranked (R : Seats α m) (r : R.Pick) (l : α → ℕ) : Prop where
  tag : l R.tag = m+1
  chosen : ∀ i, l (R.take r i) = i.val+1

omit [NeZero m] in
theorem Aligned.ranked (h : R.Aligned T) (r : R.Pick) (s : T.Pick) :
    ∃ l : α → ℕ, R.Ranked r l ∧ T.Ranked s l := by
  classical
  let p := fun a i ↦ a ∈ R.pool i ∨ a ∈ T.pool i
  have hu (a : α) (i k : Fin m) (hi : p a i) (hk : p a k) : i = k := by
    rcases hi with hi|hi <;> rcases hk with hk|hk
    · exact R.distinct _ _ _ hi hk
    · exact h.layer _ _ _ hi hk
    · exact h.symm.layer _ _ _ hi hk
    exact T.distinct _ _ _ hi hk
  let l := fun a ↦ if e : ∃ i, p a i then e.choose.val+1 else m+1
  have hh (a) (i : Fin m) (ha : p a i) : l a = i.val+1 := by
    have he : ∃ i, p a i := ⟨_,ha⟩
    simp only [l,dite_eq_left he,hu _ _ _ he.choose_spec ha]
  refine ⟨l,⟨?_,fun i ↦ hh _ i (.inl (R.belongs r i))⟩,⟨?_,fun i ↦ hh _ i (.inr (T.belongs s i))⟩⟩
  · have hn : ¬ ∃ i, p R.tag i := fun ⟨i,hi⟩ ↦ hi.elim (R.exclude i) (h.tag₁ i)
    exact dite_eq_right hn
  have hn : ¬ ∃ i, p T.tag i := fun ⟨i,hi⟩ ↦ hi.elim (h.tag₂ i) (T.exclude i)
  exact dite_eq_right hn

theorem cases_label {a : α} (ha : a ∈ (R.relay r).labels) :
    a = R.tag ∨ ∃ i, a = R.take r i := by
  obtain ⟨i,rfl⟩ := (R.mem_iff _ _).mp ha
  induction i using Fin.cases
  · exact .inl (R.at_zero r)
  exact .inr ⟨_,R.at_succ r _⟩

namespace Ranked

variable (h : R.Ranked r l)

include h

theorem inject : Set.InjOn l ↑(R.relay r).labels := by
  intro a ha b hb he
  rcases cases_label ha with rfl|⟨i,rfl⟩ <;> rcases cases_label hb with rfl|⟨k,rfl⟩
  · rfl
  · rw [h.tag,h.chosen] at he; omega
  · rw [h.chosen,h.tag] at he; omega
  rw [h.chosen,h.chosen] at he
  exact congrArg _ (Fin.ext (Nat.add_right_cancel he))

theorem bounds (a) (ha : a ∈ (R.relay r).labels) : 0 < l a ∧ l a ≤ m+1 := by
  rcases cases_label ha with rfl|⟨i,rfl⟩
  · rw [h.tag]; omega
  rw [h.chosen]; omega

omit [DecidableEq α] in
theorem entry (i : Fin (m+1)) :
    l (R.entries r i) = if i.val = 0 then m+1 else i.val := by
  induction i using Fin.cases
  · simp [h.tag,at_zero]
  simp [h.chosen,at_succ]

theorem advance (a) (ha : a ∈ (R.relay r).labels) :
    l ((R.relay r).next a) = if a = (R.relay r).tag then 1 else l a+1 := by
  obtain ⟨i,rfl⟩ := (R.mem_iff ..).mp ha
  change l (R.shift r (R.entries r i)) = if R.entries r i = R.tag then 1 else _
  have he (k : Fin (m+1)) : R.entries r k = R.tag ↔ k.val = 0 := by
    rw [← R.at_zero r,(R.inject r).eq_iff]
    exact Fin.ext_iff
  induction i using Fin.lastCases
  · simp only [R.next_last,h.tag,h.entry,he,Fin.val_last,NeZero.ne m,↓reduceIte]
  rename_i i
  simp only [R.next_entry,h.chosen,h.entry,he,Fin.val_castSucc]
  split <;> omega

end Ranked

end Seats

end CoulombBEC
