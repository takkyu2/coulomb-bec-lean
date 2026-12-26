module

public import CoulombBEC.ClearanceBound

/-!
# Attaching physical levels to the labels of a relay, including a moving tag
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

open Curve

variable {b : Box} {τ D T : ℝ} {m : ℕ} {P Q : Curve b D m}
  {s t : Finset (Fin b.N)} {j : PathGrid b τ} {o u : j.Point}

variable {I S U : Finset (Fin b.N)} {L : ℝ} {C : Fin b.N → ℝ}

variable {A : Relay (Fin b.N)} {l : Fin b.N → ℕ} {a : j.Vertex}

structure LabeledRow (j : PathGrid b τ) (P : Curve b D m) (A : Relay (Fin b.N))
    (u : j.Point) (a : j.Vertex) (l : Fin b.N → ℕ) : Prop where
  inject : Set.InjOn l ↑A.labels
  pos : ∀ i ∈ A.labels, 0 < l i
  bound : ∀ i ∈ A.labels, l i ≤ m+1
  exit : l A.tag = m+1
  near : ∀ i ∈ A.labels, spatial b (P.loc (l i)) (j.location u i) ≤ D
  entry : spatial b (P.loc 0) (meshSite a) ≤ D

def Follows {b : Box} {τ : ℝ} {j : PathGrid b τ} (A : Relay (Fin b.N)) (u : j.Point) (a : j.Vertex)
    (I : Finset (Fin b.N)) (o : j.Point) :=
  ∀ i ∈ I, o i ≠ u i → i = A.tag ∧ o i = a

namespace LabeledRow

variable (h : j.LabeledRow P A u a l)

def home (h : j.LabeledRow P A u a l) : P.Samples A.labels (j.location u) :=
  ⟨l,h.inject,h.bound,h.near⟩

def kept (h : j.LabeledRow P A u a l) (Q : Curve b D m)
    (hs : s ⊆ A.labels) (ho : Follows A u a s o) : j.KeptRow P Q s o u where
  moved := {
    level := fun i ↦ if o i = u i then l i else 0
    inj := by
      intro i hi k hk he
      dsimp at he
      split at he <;> rename_i ei <;> split at he <;> rename_i ek
      · exact h.inject (hs hi) (hs hk) he
      · exact False.elim (ne_of_gt (h.pos _ (hs hi)) he)
      · exact False.elim (ne_of_gt (h.pos _ (hs hk)) he.symm)
      exact (ho i hi ei).1.trans (ho k hk ek).1.symm
    bound := by
      intro i hi
      split
      · exact h.bound _ (hs hi)
      omega
    near := by
      intro i hi
      change spatial b (P.loc (if o i = u i then l i else 0)) (meshSite (o i)) ≤ D
      split <;> rename_i e
      · rw [e]
        exact h.near _ (hs hi)
      rw [(ho i hi e).2]
      exact h.entry }
  home := h.home.shrink hs
  tag := A.tag
  unique := fun i hi he ↦ (ho i hi he).1
  away := by
    intro i _ he
    change P.sep Q (if o i = u i then l i else 0) = _
    rw [ite_eq_right he,P.sep_start]
  base := by
    intro i hi he
    change P.sep Q (l i) = _
    rw [(ho i hi he).1,h.exit,P.sep_end]

include h in
theorem located {i} (hi : i ∈ A.labels) {x : j.Vertex}
    (he : x = u i ∨ i = A.tag ∧ x = a) (Q : Curve b D m) :
    ∃ k ≤ m+1, spatial b (P.loc k) (meshSite x) ≤ D ∧ P.sep Q k = P.sep Q (l i) := by
  rcases he with rfl|⟨rfl,rfl⟩
  · exact ⟨_,h.bound _ hi,h.near _ hi,rfl⟩
  exact ⟨0,Nat.zero_le _,h.entry,by rw [h.exit,P.sep_start,P.sep_end]⟩

end LabeledRow

end PathGrid

end CoulombBEC
