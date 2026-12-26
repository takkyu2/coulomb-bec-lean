module

public import CoulombBEC.Tickets

/-!
# Row reduction for a simultaneous change of all the particle laws
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {p q : I → J → ℝ} {H : I → I → J → J → ℝ}

def rowInteraction (H : I → I → J → J → ℝ) (p q : I → J → ℝ) :=
  ∑ i, ∑ j ∈ univ.erase i, independentPayoff (p i) (q j) (H i j)

def rowChange (H : I → I → J → J → ℝ) (p q : I → J → ℝ) (i : I) (v : J) :=
  ∑ j ∈ univ.erase i, (ticketAvg (p j) (H i j v) - ticketAvg (q j) (H i j v))

theorem erased_swap (G : I → I → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, G i j = ∑ i, ∑ j ∈ univ.erase i, G j i := by
  simp only [sum_erase_eq_sub (mem_univ _),sum_sub_distrib]
  rw [sum_comm]

theorem rowInteraction_flip (hs : ∀ i j v w, H i j v w = H j i w v)
    (p q : I → J → ℝ) : rowInteraction H p q = rowInteraction H q p := by
  unfold rowInteraction
  rw [erased_swap]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ payoff_flip _ _ _ _ (hs j i)

theorem rowInteraction_dif (H : I → I → J → J → ℝ) (p q k : I → J → ℝ) :
    rowInteraction H k p - rowInteraction H k q =
      ∑ i, ticketAvg (k i) (rowChange H p q i) := by
  simp only [rowInteraction,← sum_sub_distrib,payoff_avg]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold rowChange
  rw [ticket_sum]
  exact sum_congr rfl fun j _ ↦ (ticket_sub ..).symm

theorem rowInteraction_le (hs : ∀ i j v w, H i j v w = H j i w v)
    {C : I → ℝ} (hp : ∀ i, ticketAvg (p i) (rowChange H p q i) ≤ C i)
    (hq : ∀ i, ticketAvg (q i) (rowChange H p q i) ≤ C i) :
    rowInteraction H p p ≤ rowInteraction H q q + 2 * ∑ i, C i := by
  have ha := sum_le_sum (s:=univ) fun i _ ↦ hp i
  have hb := sum_le_sum (s:=univ) fun i _ ↦ hq i
  rw [← rowInteraction_dif] at ha hb
  rw [rowInteraction_flip hs q p] at hb
  linarith only [ha,hb]

end CoulombBEC
