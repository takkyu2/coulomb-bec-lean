module

public import CoulombBEC.RelayLabels

/-!
# Conservation of sampled terminal cells even when both tags coincide
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

variable {α β : Type} [DecidableEq α]

theorem relocate_sum (s : Finset α) (f : α → β) (G : β → ℝ) (i : α) (a : β) :
    (∑ k ∈ s, G (Function.update f i a k)) =
      (∑ k ∈ s, G (f k)) + (if i ∈ s then G a - G (f i) else 0) := by
  have he (k : α) : G (Function.update f i a k) - G (f k) =
      (if i = k then G a - G (f i) else 0) := by
    by_cases h : k=i
    · subst k
      simp
    simp [Function.update_of_ne h,Ne.symm h]
  rw [add_comm,← sub_eq_iff_eq_add,← sum_sub_distrib]
  simp only [he,sum_ite_eq]

namespace Relay

variable (A B : Relay α)

def reverseSites (f : α → β) (a b : β) :=
  Function.update (Function.update f A.tag a) (A.other B) b

theorem conservation (f : α → β) (a b : β)
    (he : A.tag = B.tag → f A.last = f A.tag) (G : β → ℝ) :
    (∑ i ∈ A.affected B, (G (Function.update f A.tag a i) + G (Function.update f B.tag b i))) =
      ∑ i ∈ A.affected B, (G (f i) + G (A.reverseSites B f a b i)) := by
  have hh : Function.update f A.tag a (A.other B) = f B.tag := by
    rw [Function.update_of_ne (A.other_ne B),other]
    split
    · next h => rw [he h,h]
    rfl
  have hm : A.other B ∈ A.affected B ↔ B.tag ∈ A.affected B := by
    by_cases ht : A.tag=B.tag
    · rw [other,ite_eq_left ht,← ht]
      exact iff_of_true (A.common B ht).2 (A.common B ht).1
    rw [other,ite_eq_right ht]
  rw [sum_add_distrib,sum_add_distrib,reverseSites,
    relocate_sum _ _ _ (A.other B),relocate_sum,relocate_sum,hh]
  simp only [hm]
  ring

end Relay

end CoulombBEC
