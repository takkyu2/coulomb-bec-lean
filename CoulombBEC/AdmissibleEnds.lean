module

public import CoulombBEC.RelayContacts

/-!
# Accounting for both changed terminals, also when their original tag coincides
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

variable {X : j.Pairing} {l : Fin b.N → ℕ}

namespace Pairing

def Allowed (X : j.Pairing) (o : j.Point) :=
  ∀ i, o i = X.base i ∨ (i = X.one.tag ∧ o i = X.a) ∨
    (i = X.two.tag ∨ i = X.one.other X.two) ∧ o i = X.c

theorem proposed (X : j.Pairing) : X.Allowed X.proposal.terminal := fun _ ↦ .inl rfl

theorem firstAllowed (X : j.Pairing) : X.Allowed X.first.terminal := by
  intro i
  exact (changed_at (u:=X.base) (t:=X.one.tag) (a:=X.a) (i:=i) (Or.inr rfl)).imp_right
    Or.inl

theorem secondAllowed (X : j.Pairing) : X.Allowed X.second.terminal := by
  intro i
  exact (changed_at (u:=X.base) (t:=X.two.tag) (a:=X.c) (i:=i) (Or.inr rfl)).imp_right
    (fun he ↦ .inr ⟨.inl he.1,he.2⟩)

theorem reverseAllowed (X : j.Pairing) : X.Allowed X.reverse.terminal := by
  intro i
  by_cases hi : i = X.one.other X.two
  · exact .inr (.inr ⟨.inr hi,by
      rw [hi,reverse,Relay.reverseSites]
      exact Function.update_self ..⟩)
  have he : X.reverse.terminal i = X.first.terminal i := Function.update_of_ne hi ..
  rw [he]
  exact X.firstAllowed i

theorem Allowed.two (h : X.Allowed o) :
    (∑ i ∈ X.labels, flag (o i ≠ X.base i)) ≤ 2 := by
  refine moved_pair (a:=X.one.tag) (c:=X.one.other X.two) fun i _ hi ↦ ?_
  rcases h i with e|e|⟨e|e,_⟩
  · exact (hi e).elim
  · exact .inl e.1
  · by_cases he : X.one.tag = X.two.tag
    · exact .inl (e.trans he.symm)
    exact .inr (by rw [Relay.other,ite_eq_right he,e])
  exact .inr e

theorem Routed.last (h : X.Routed P Q l) : l X.one.last = m := by
  have he := h.advance _ X.one.last_mem
  rw [X.one.next_last,h.one.exit,ite_eq_right X.one.last_ne] at he
  omega

theorem Routed.ambient (h : X.Routed P Q l) (he : X.Allowed o) :
    j.AmbientRows X.labels o X.base (2*tubeSum D) :=
  ⟨samples_count h.one.home h.two.home,he.two⟩

theorem Routed.position (h : X.Routed P Q l) (he : X.Allowed o) {i} (hi : i ∈ X.labels) :
    ∃ k ≤ m+1, (spatial b (P.loc k) (j.location o i) ≤ D ∨
      spatial b (Q.loc k) (j.location o i) ≤ D) ∧
      |P.sep Q (l i) - P.sep Q k| ≤ 2*D := by
  have hd := P.pace
  have hz : 0 ≤ 2*D := by positivity
  rcases he i with e|⟨ei,e⟩|⟨ei,e⟩
  · refine ⟨l i,?_,?_,by simpa using hz⟩
    · exact (mem_union.mp hi).elim (h.one.bound i) (h.two.bound i)
    have ho : j.location o i = j.location X.base i := congrArg meshSite e
    rw [ho]
    exact (mem_union.mp hi).imp (h.one.near i) (h.two.near i)
  · refine ⟨0,Nat.zero_le _,Or.inl ?_,?_⟩
    · rw [location,e]; exact h.one.entry
    rw [ei,h.one.exit,P.sep_end,P.sep_start,sub_self,abs_zero]
    exact hz
  refine ⟨0,Nat.zero_le _,Or.inr ?_,?_⟩
  · rw [location,e]; exact h.two.entry
  have hi' : i = X.two.tag ∨ i = X.one.last := by
    unfold Relay.other at ei
    split at ei <;> tauto
  rw [P.sep_start,← P.sep_end]
  rcases hi' with hi'|hi'
  · rw [hi',h.two.exit,sub_self,abs_zero]; exact hz
  rw [hi',h.last,abs_sub_le_iff]
  have hu := P.sep_lip Q (Nat.le_succ m) le_rfl
  have hv := P.sep_lip Q le_rfl (Nat.le_succ m)
  simp [Nat.dist] at hu hv
  constructor <;> linarith only [hu,hv]

end Pairing

end PathGrid

end CoulombBEC
