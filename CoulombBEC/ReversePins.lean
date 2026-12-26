module

public import CoulombBEC.RelayPins

/-!
# A second tag at the same label uses its predecessor as the new endpoint
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Pairing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {P : j.Pairing} {i : Fin b.N}

theorem Steps.alternate (h : P.Steps) (hi : i ∈ P.one.labels) :
    j.within (P.wide/128-1/128) (P.reverse.terminal i) (P.second.terminal (P.one.next i)) := by
  by_cases he : i = P.one.other P.two
  · have hm := P.large
    have ha : P.reverse.terminal i = P.c := by
      simp only [reverse,Relay.reverseSites,he,Function.update_self]
    have hc : P.second.terminal (P.one.next i) = P.c := by
      simp only [second,change,(h.other hi).mp he,Function.update_self]
    rw [ha,hc]
    exact within.refl _ (by linarith)
  have hn : P.one.next i ≠ P.two.tag := mt (h.other hi).mpr he
  simp only [reverse,second,change,Relay.reverseSites,Function.update_of_ne he,
    Function.update_of_ne hn]
  exact (h.one i hi).flip

theorem Steps.back (h : P.Steps)
    (hp : ∀ i ∈ P.one.labels, P.first.reachable i)
    (hq : ∀ i ∈ P.two.labels, P.second.reachable i) (hi : i ∈ P.labels) :
    P.reverse.reachable i := by
  by_cases ha : i ∈ P.one.labels
  · by_cases he : i ∈ P.one.affected P.two
    · have hr : P.reverse.radius i = P.wide := by simp [reverse,he]
      rw [Layout.reachable,hr]
      by_cases hb : P.one.next i ∈ P.two.labels
      · exact (h.alternate ha).extend (change_small (P:=P) (A:=P.two) (a:=P.c)
          (z:=P.w) hb (hq _ hb)) (by linarith)
      have hn : i ≠ P.one.other P.two := fun e ↦
        hb (((h.other ha).mp e).symm ▸ P.two.member)
      have hx : P.reverse.terminal i = P.first.terminal i := Function.update_of_ne hn _ _
      have hy : P.reverse.initial i = P.first.initial i := by
        simp only [reverse,first,change,Function.comp_apply,P.two.support _ hb]
      rw [hx,hy]
      exact le_trans (change_small (P:=P) (A:=P.one) (a:=P.a) (z:=P.z) ha (hp _ ha))
        (div_le_div_of_nonneg_right P.large (by norm_num))
    exact (P.others₁ ha he).reach (hp i ha)
  have hb := (mem_union.mp hi).resolve_left ha
  exact (P.others₂ hb ha).reach (hq i hb)

end PathGrid.Pairing

end CoulombBEC
