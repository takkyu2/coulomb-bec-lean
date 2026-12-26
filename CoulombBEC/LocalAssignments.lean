module

public import CoulombBEC.ContactLabels

/-!
# The four choices involve only the original destinations and two extra sites
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Pairing

variable {b : Box} {τ T K : ℝ} {j : PathGrid b τ} {P : j.Pairing} {i : Fin b.N}
    {t : Finset Space} {r : j.Path}

def spot (P : j.Pairing) (i : Fin b.N) (v : j.Vertex) (z : Site) :=
  (v = P.base i ∧ z = P.center i) ∨ (v = P.a ∧ z = P.z) ∨ (v = P.c ∧ z = P.w)

structure Assignment (P : j.Pairing) (L : j.Layout) : Prop where
  width : ∀ i, L.radius i = 1 ∨ L.radius i = P.wide
  placed : ∀ i, P.spot i (L.terminal i) (L.origin i)

theorem basic (P : j.Pairing) : P.Assignment P.proposal :=
  ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inl ⟨rfl,rfl⟩⟩

theorem left (P : j.Pairing) : P.Assignment P.first := by
  constructor
  · intro i
    simp only [first,change]
    split <;> simp
  intro i
  by_cases h : i = P.one.tag
  · subst i
    exact Or.inr (Or.inl (by simp [first,change]))
  exact Or.inl (by simp [first,change,Function.update_of_ne h])

theorem right (P : j.Pairing) : P.Assignment P.second := by
  constructor
  · intro i
    simp only [second,change]
    split <;> simp
  intro i
  by_cases h : i = P.two.tag
  · subst i
    exact Or.inr (Or.inr (by simp [second,change]))
  exact Or.inl (by simp [second,change,Function.update_of_ne h])

theorem back (P : j.Pairing) : P.Assignment P.reverse := by
  constructor
  · intro i
    simp only [reverse]
    split <;> simp
  intro i
  by_cases h : i = P.one.other P.two
  · subst i
    exact Or.inr (Or.inr (by simp [reverse,Relay.reverseSites]))
  simp only [reverse,Relay.reverseSites,Function.update_of_ne h]
  exact P.left.placed i

structure Local (P : j.Pairing) (T : ℝ) : Prop where
  base : ∀ i ∈ P.labels, j.Covers (P.base i) (P.center i) P.wide T
  first : j.Covers P.a P.z P.wide T
  second : j.Covers P.c P.w P.wide T

structure Measured (P : j.Pairing) (t : Finset Space) (K : ℝ) (r : j.Path) : Prop where
  base : ∀ i ∈ P.labels, j.Managed t P.labels r P.base (P.center i) K
  first : j.Managed t P.labels r P.base P.z K
  second : j.Managed t P.labels r P.base P.w K

theorem Assignment.covers {L : j.Layout} (h : P.Assignment L)
    (hl : P.Local T) (hi : i ∈ P.labels) :
    j.Covers (L.terminal i) (L.origin i) P.wide T := by
  rcases h.placed i with he|he|he <;> rw [he.1,he.2]
  · exact hl.base i hi
  · exact hl.first
  exact hl.second

theorem Assignment.measure {L : j.Layout} (h : P.Assignment L)
    (hm : P.Measured t K r) (hi : i ∈ P.labels) :
    j.Managed t P.labels r P.base (L.origin i) K := by
  rcases h.placed i with he|he|he <;> rw [he.2]
  · exact hm.base i hi
  · exact hm.first
  exact hm.second

end PathGrid.Pairing

end CoulombBEC
