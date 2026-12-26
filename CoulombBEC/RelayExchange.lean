module

public import CoulombBEC.RelayLayout

/-!
# Only common labels and their first predecessors have a nontrivial four-mass quotient
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Pairing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ}
    (P : j.Pairing) {i : Fin b.N} {S : Finset (Fin b.N)}

theorem others₁ (ha : i ∈ P.one.labels) (hi : i ∉ P.one.affected P.two) :
    P.first.coincides P.reverse i := by
  have hn : i ∉ P.two.labels ∧ P.one.next i ∉ P.two.labels := by
    rw [Relay.affected_iff] at hi
    exact not_or.mp fun hh ↦ hi ⟨ha,hh⟩
  have he : i ≠ P.one.other P.two := by
    unfold Relay.other
    split
    · next ht => exact fun hu ↦ hi (hu.symm ▸ (P.one.common P.two ht).2)
    exact fun hu ↦ hn.1 (hu.symm ▸ P.two.member)
  simp [Layout.coincides,first,change,reverse,Relay.reverseSites,Function.update_of_ne he,ha,
    P.two.support _ hn.2,hi]

theorem others₂ (ha : i ∈ P.two.labels) (hi : i ∉ P.one.labels) :
    P.second.coincides P.reverse i := by
  have hn : i ∉ P.one.affected P.two := fun hh ↦ hi ((P.one.affected_iff P.two i).mp hh).1
  have he : i ≠ P.one.tag := fun hp ↦ hi (hp.symm ▸ P.one.member)
  have ht : Function.update P.base P.two.tag P.c i =
      P.one.reverseSites P.two P.base P.a P.c i := by
    by_cases h : P.one.tag = P.two.tag
    · have hx : i ≠ P.one.last := fun eq ↦ hi (eq.symm ▸ P.one.last_mem)
      rw [Relay.reverseSites,Relay.other,ite_eq_left h,Function.update_of_ne hx,
        Function.update_of_ne he,← h]
      exact Function.update_of_ne he _ _
    rw [Relay.reverseSites,Relay.other,ite_eq_right h]
    by_cases hh : i = P.two.tag
    · simp [hh]
    rw [Function.update_of_ne hh,Function.update_of_ne hh,Function.update_of_ne he]
  simp only [Layout.coincides,second,change,reverse,Function.comp_apply,
    P.one.support _ hi,ha,hn,↓reduceIte,ht,and_self]

theorem exchange (hs : S ⊆ P.labels) (he : P.one.affected P.two ⊆ S) :
    Exchange (slicePair P.one.labels P.two.labels S hs) (P.one.affected P.two)
      P.proposal P.first P.second P.reverse := by
  refine ⟨fun i hi ↦ P.unchanged (mem_sdiff.mp hi).2 _ _,
    fun i hi ↦ P.unchanged (mem_sdiff.mp hi).2 _ _,?_,?_,he,?_,P.conservation⟩
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    exact P.others₁ ha (fun hn ↦ hb (he hn))
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    exact P.others₂ ha (fun hn ↦ hb (he ((P.one.affected_iff _ i).mpr ⟨hn,Or.inl ha⟩)))
  intro i hi hn
  by_cases ha : i ∈ P.one.labels
  · have hb : i ∉ P.two.labels :=
      fun hh ↦ hn ((P.one.affected_iff _ i).mpr ⟨ha,Or.inl hh⟩)
    exact Or.inr ⟨P.others₁ ha hn,P.unchanged hb _ _⟩
  exact Or.inl ⟨P.unchanged ha _ _,P.others₂ ((mem_union.mp (hs hi)).resolve_left ha) ha⟩

end PathGrid.Pairing

end CoulombBEC
