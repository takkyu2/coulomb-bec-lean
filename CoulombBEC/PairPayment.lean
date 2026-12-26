module

public import CoulombBEC.MeanBracket
public import CoulombBEC.FreeSlot

/-!
# Paying a contact on a free slot, with zero singularity cost away from contact
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ}
    {μ : j.Tracks → ℝ} {i k : Fin b.N} {C : Fin b.N → ℝ}
    {o u : j.Point}

structure ClockOK (j : PathGrid b τ) (T : ℝ) : Prop where
  pos : 0 < τ
  small : τ ≤ 1
  side : 1 < b.side/2
  scale : 1 ≤ T
  capped : 0 < j.cap
  cap : j.cap ≤ 1

def toll (j : PathGrid b τ) (T : ℝ) (C : Fin b.N → ℝ) (o u : j.Point)
    (i k : Fin b.N) :=
  j.edgeFloor T (o i) (o k) (u i) (u k) + j.touch T (o i) (o k) * (C i + C k)

def settles (j : PathGrid b τ) (T : ℝ) (C : Fin b.N → ℝ) (μ : j.Tracks → ℝ)
    (o : j.Point) (i k : Fin b.N) :=
  j.touch T (o i) (o k) = 0 ∨ j.freeSlot T μ i (C i) ∨ j.freeSlot T μ k (C k)

theorem ClockOK.pay (h : j.ClockOK T) (hm : ∀ x, 0 ≤ μ x) (hp : ∀ i, 0 ≤ C i)
    (hi : j.secured T μ i) (hk : j.secured T μ k) (hne : i ≠ k) (hs : j.settles T C μ o i k)
    (u : j.Point) :
    Paid μ (fun x ↦ j.dipoleAct (bringHome o x) u i k) (j.toll T C o u i k) := by
  simp only [dipoleAct_home,toll]
  have ht := show 0 ≤ j.touch T (o i) (o k) from flag_nn _
  have hd (x) (hx : μ x ≠ 0) := (hi _ hx).action (hk _ hx) h.pos h.small h.side h.scale
    h.capped h.cap (o i) (o k) (u i) (u k)
  refine ⟨fun x hx ↦ le_trans (neg_le_neg (le_add_of_nonneg_right
    (mul_nonneg ht (add_nonneg (hp i) (hp k))))) (hd x hx).1,?_⟩
  rcases hs with hs|hs|hs
  · refine MeanBound.everywhere hm fun x hx ↦ ?_
    simpa only [hs,zero_mul] using (hd x hx).2
  · exact (hs.cost hk hne h.pos h.small h.side h.scale h.capped h.cap _ _ _ _).widen hm
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hp k)) ht))
  have he := hs.cost hi hne.symm h.pos h.small h.side h.scale h.capped h.cap
    (o k) (o i) (u k) (u i)
  simp only [j.costPair_swap (o k) (o i) (u k) (u i),j.edgeFloor_flip T (o k) (o i) (u k) (u i),
    j.touch_flip T (o k) (o i)] at he
  exact he.widen hm
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp i)) ht))

end PathGrid

end CoulombBEC
