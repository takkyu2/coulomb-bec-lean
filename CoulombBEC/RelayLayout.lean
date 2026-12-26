module

public import CoulombBEC.TerminalConservation
public import CoulombBEC.GroupSelection

/-!
# Closed, changed, and joint reverse arrangements for two relays
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ} {j : PathGrid b τ}

structure Pairing (j : PathGrid b τ) where
  one : Relay (Fin b.N)
  two : Relay (Fin b.N)
  old : j.Point
  base : j.Point
  center : Fin b.N → Site
  a : j.Vertex
  c : j.Vertex
  z : Site
  w : Site
  wide : ℝ
  large : 1 ≤ wide
  last : one.tag = two.tag → center one.last = center one.tag

namespace Pairing

variable (P : j.Pairing)

def labels := P.one.labels ∪ P.two.labels

def proposal : j.Layout :=
  ⟨P.old,P.base,fun _ ↦ P.wide,fun _ ↦ P.large,P.center⟩

def change (A : Relay (Fin b.N)) (a : j.Vertex) (z : Site) : j.Layout where
  initial := P.old ∘ A.next
  terminal := Function.update P.base A.tag a
  radius := fun i ↦ if i ∈ A.labels then 1 else P.wide
  pos i := by split <;> first | exact le_rfl | exact P.large
  origin := Function.update P.center A.tag z

def first := P.change P.one P.a P.z
def second := P.change P.two P.c P.w

def reverse : j.Layout where
  initial := (P.old ∘ P.two.next) ∘ P.one.next
  terminal := P.one.reverseSites P.two P.base P.a P.c
  radius := fun i ↦ if i ∈ P.one.affected P.two then P.wide else 1
  pos i := by split <;> first | exact P.large | exact le_rfl
  origin := P.one.reverseSites P.two P.center P.z P.w

theorem conservation : ∀ G : Site → ℝ,
    (∑ i ∈ P.one.affected P.two, (G (P.first.origin i) + G (P.second.origin i))) =
      ∑ i ∈ P.one.affected P.two, (G (P.proposal.origin i) + G (P.reverse.origin i)) :=
  P.one.conservation P.two P.center P.z P.w P.last

theorem unchanged {A : Relay (Fin b.N)} {i : Fin b.N} (hi : i ∉ A.labels)
    (a : j.Vertex) (z : Site) : (P.change A a z).coincides P.proposal i := by
  have he : i ≠ A.tag := fun hn ↦ hi (hn.symm ▸ A.member)
  simp [Layout.coincides,change,proposal,A.support i hi,Function.update_of_ne he,hi]

theorem changed_outside (A : Relay (Fin b.N)) (a : j.Vertex) (z : Site) :
    (P.change A a z).outside P.proposal A.labels :=
  ⟨fun _ hi ↦ (P.unchanged hi a z).2.1,fun _ hi ↦ (P.unchanged hi a z).1⟩

theorem combined_outside : P.reverse.outside P.proposal P.labels := by
  have he (i) (hi : i ∉ P.labels) : i ∉ P.one.labels ∧ i ∉ P.two.labels := by
    simpa only [labels,mem_union,not_or] using hi
  constructor
  · intro i hi
    have hk : i ≠ P.one.tag := fun h ↦ (he _ hi).1 (h.symm ▸ P.one.member)
    have hh : i ≠ P.one.other P.two := fun h ↦ hi (h.symm ▸ P.one.other_mem P.two)
    simp [reverse,Relay.reverseSites,Function.update_of_ne hk,Function.update_of_ne hh,proposal]
  intro i hi
  simp [reverse,proposal,P.one.support _ (he _ hi).1,P.two.support _ (he _ hi).2]

end Pairing
end PathGrid

end CoulombBEC
