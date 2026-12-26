module

public import CoulombBEC.CloseLevels

/-!
# The deterministic close levels cover the contact and overlap conditions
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

theorem changed_at {x a : j.Vertex} {i t : Fin b.N}
    (he : x = u i ∨ x = Function.update u t a i) :
    x = u i ∨ i = t ∧ x = a := by
  rcases he with he|rfl
  · exact .inl he
  by_cases h : i = t
  · exact .inr ⟨h,by rw [h,Function.update_self]⟩
  exact .inl (Function.update_of_ne h ..)

namespace Routed

variable (h : X.Routed P Q l)

include h

theorem shared {i} (hi : i ∈ X.one.labels) (hk : i ∈ X.two.labels) :
    P.sep Q (l i) ≤ 2*D := by
  refine (P.sep_le Q _).trans ?_
  unfold Curve.gap
  let z := j.location X.base i
  have ha : spatial b (P.loc (l i)) z ≤ D := h.one.near i hi
  have hb : spatial b (Q.loc (l i)) z ≤ D := h.two.near i hk
  linarith only [spatial.tri b (P.loc (l i)) (Q.loc (l i)) z,
    spatial.flip b z (Q.loc (l i)),ha,hb]

theorem near_next {i} (hi : i ∈ X.one.labels) :
    P.sep Q (l i) ≤ P.sep Q (l (X.one.next i)) + 2*D := by
  rw [h.advance i hi]
  split <;> rename_i he
  · rw [he,h.one.exit,P.sep_end,← P.sep_start]
    simpa [Nat.dist] using P.sep_lip Q (Nat.zero_le _) (by omega : 1 ≤ m+1)
  have hh : l i+1 ≤ m+1 := by
    have hk := h.one.bound _ (X.one.next_mem hi)
    rwa [h.advance i hi,ite_eq_right he] at hk
  simpa [Nat.dist] using P.sep_lip Q (h.one.bound i hi) hh

theorem affected (ht : 0 < T) :
    X.one.affected X.two ⊆ X.strip P Q l (widthCut D T) := by
  have hd := P.pace
  have hu : 2*D ≤ threshold D T := by
    unfold threshold
    nlinarith
  intro i hi
  obtain ⟨hi,hk⟩ := (X.one.affected_iff X.two i).mp hi
  refine mem_strip.mpr ⟨mem_union_left _ hi,?_⟩
  unfold widthCut
  rcases hk with hk|hk
  · exact (h.shared hi hk).trans (le_add_of_nonneg_left (threshold_pos hd ht).le)
  exact (h.near_next hi).trans
    (add_le_add_left ((h.shared (X.one.next_mem hi) hk).trans hu) _)

theorem contacts (ht : 0 < T) : X.Contacts (X.strip P Q l (widthCut D T)) T := by
  refine ⟨strip_sub ..,h.affected ht,?_⟩
  intro i hi k hk he x hx y hy
  obtain ⟨p,hp,hx',ha⟩ := h.one.located hi (changed_at hx) Q
  obtain ⟨q,hq,hy',hb⟩ := h.two.located hk (changed_at hy) P
  rw [touch,flag,ite_eq_right]
  intro hw
  have hd := P.pace
  have hc : threshold D T ≤ widthCut D T := le_add_of_nonneg_right (by positivity)
  have hh := contact_levels h.along hp hq hx' hy' hw.spatial
  rw [Q.sep_flip] at hb
  rw [ha,hb] at hh
  exact he.elim (fun e ↦ e (mem_strip.mpr ⟨mem_union_left _ hi,hh.1.trans hc⟩))
    (fun e ↦ e (mem_strip.mpr ⟨mem_union_right _ hk,hh.2.trans hc⟩))

end Routed

end Pairing

end PathGrid

end CoulombBEC
