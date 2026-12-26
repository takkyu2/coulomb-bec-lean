module

public import CoulombBEC.RelayExchange

/-!
# Reachability of the proposal after cyclic permutation of the starts
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ B R : ℝ} {j : PathGrid b τ}
    {a c d : j.Vertex} {P : j.Pairing} {A : Relay (Fin b.N)} {i : Fin b.N}

theorem within.refl (a : j.Vertex) (hr : 0 ≤ R) : j.within R a a := by
  rw [within,gap,sub_self,map_zero,siteRadius_zero]
  exact hr

theorem within.extend {S : ℝ} (h : j.within R a c) (h' : j.within S c d)
    (he : R+S ≤ B) : j.within B a d := by
  have hx : j.gap a d = j.gap a c + j.gap c d := by
    simp only [gap,map_sub]
    abel
  rw [within,hx]
  exact (siteRadius_add b.side_pos _ _).trans ((add_le_add h h').trans he)

theorem Layout.coincides.reach {D L : j.Layout} (h : D.coincides L i) (hd : D.reachable i) :
    L.reachable i := by rwa [Layout.reachable,← h.1,← h.2.1,← h.2.2]

namespace Pairing

def steps (P : j.Pairing) (A : Relay (Fin b.N)) (a : j.Vertex) :=
  ∀ i ∈ A.labels, j.within (P.wide/128-1/128) (P.base (A.next i))
    (Function.update P.base A.tag a i)

structure Steps (P : j.Pairing) : Prop where
  one : P.steps P.one P.a
  two : P.steps P.two P.c
  boundary : P.two.tag ∈ P.one.labels → P.one.tag = P.two.tag

theorem change_small {z : Site} (hi : i ∈ A.labels) (h : (P.change A a z).reachable i) :
    j.within (1/128) (Function.update P.base A.tag a i) (P.old (A.next i)) := by
  simpa only [Layout.reachable,change,hi,↓reduceIte,Function.comp_apply] using h

theorem steps.proposal {z : Site} (hs : P.steps A a)
    (hp : ∀ k ∈ A.labels, (P.change A a z).reachable k) (hi : i ∈ A.labels) :
    P.proposal.reachable i := by
  have hm := A.prev_mem hi
  have hh := (hs _ hm).extend (change_small hm (hp _ hm))
    (show P.wide/128-1/128+1/128 ≤ P.wide/128 by linarith)
  rw [A.next.apply_symm_apply] at hh
  exact hh

theorem Steps.base (h : P.Steps)
    (hp : ∀ i ∈ P.one.labels, P.first.reachable i)
    (hq : ∀ i ∈ P.two.labels, P.second.reachable i) (hi : i ∈ P.labels) :
    P.proposal.reachable i := by
  rcases mem_union.mp hi with hi | hi
  · exact h.one.proposal (z:=P.z) hp hi
  exact h.two.proposal (z:=P.w) hq hi

theorem Steps.other (h : P.Steps) (hi : i ∈ P.one.labels) :
    i = P.one.other P.two ↔ P.one.next i = P.two.tag := by
  by_cases he : P.one.tag = P.two.tag
  · rw [Relay.other,ite_eq_left he,← he,← P.one.next_last]
    exact P.one.next.injective.eq_iff.symm
  rw [Relay.other,ite_eq_right he]
  exact iff_of_false (fun ht ↦ he (h.boundary (ht ▸ hi)))
    (fun ht ↦ he (h.boundary (ht ▸ P.one.next_mem hi)))

end Pairing
end PathGrid

end CoulombBEC
