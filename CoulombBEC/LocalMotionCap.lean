module

public import CoulombBEC.ReferenceMotion
public import CoulombBEC.TicketPairs

/-!
# Energy gain of the near placements, retaining the full directed repulsion
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {L : ℝ}
    {a : I → ℝ} {r : I → J → ℝ} {H : I → I → Decision J → Decision J → ℝ}

theorem local_gain {m L k : ℝ} {R : J → ℝ} {G : Decision J → ℝ}
    (hg : draw R G ≤ G none + k) :
    ticketAvg (localMotion L m R) G ≤ G none + moveFactor L * m^2 * k := by
  rw [local_avg]
  have hv := mul_le_mul_of_nonneg_left hg (mul_nonneg (moveFactor_pos L).le (sq_nonneg m))
  linarith only [hv]

theorem local_pair_gain {m n L k e : ℝ} {r t : J → ℝ} {G : Decision J → Decision J → ℝ}
    (ht : Ticket (localMotion L m r))
    (hg : draw r (fun v ↦ G v none) ≤ G none none + k)
    (hv : ∀ v, draw t (G v) ≤ G v none + e) :
    independentPayoff (localMotion L m r) (localMotion L n t) G ≤
      G none none + moveFactor L*m^2*k + moveFactor L*n^2*e := by
  rw [payoff_avg]
  have hz (v) := local_gain (m:=n) (L:=L) (hv v)
  refine (ht.mono hz).trans ?_
  rw [ticket_add (f:=fun v ↦ G v none) (g:=fun _ ↦ moveFactor L*n^2*e),ht.const]
  exact add_le_add (local_gain hg) le_rfl

def closeWeight (W : I → I → ℝ) (i : I) := ∑ j ∈ univ.erase i, W i j

def markedLoad (W : I → I → ℝ) (a : I → ℝ) := ∑ i, closeWeight W i * a i ^ 2

theorem local_pair_sum (L e c : ℝ) (W : I → I → ℝ)
    (ht : ∀ i, Ticket (localMotion L (a i) (r i)))
    (hg : ∀ i j, i ≠ j → draw (r i) (fun v ↦ H i j v none) ≤ H i j none none + (e-c*W i j))
    (hv : ∀ i j, i ≠ j → ∀ v, draw (r j) (H i j v) ≤ H i j v none + e) :
    rowInteraction H (fun i ↦ localMotion L (a i) (r i)) (fun i ↦ localMotion L (a i) (r i)) ≤
      (∑ i, ∑ j ∈ univ.erase i, H i j none none) +
      2 * (↑(Fintype.card I - 1) * e * moveFactor L) * (∑ i, a i^2) -
      c * moveFactor L * markedLoad W a := by
  have he := sum_le_sum (s:=univ) fun i _ ↦ sum_le_sum (s:=univ.erase i) fun j hj ↦
    local_pair_gain (n:=a j) (ht i) (hg i j (ne_of_mem_erase hj).symm)
      (hv i j (ne_of_mem_erase hj).symm)
  refine he.trans (le_of_eq ?_)
  simp only [mul_sub,sum_add_distrib,sum_sub_distrib]
  have hw : (∑ i, ∑ j ∈ univ.erase i, moveFactor L*a i^2*(c*W i j)) =
      c*moveFactor L*markedLoad W a := by
    unfold markedLoad closeWeight
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum,← mul_sum]
    ring
  rw [hw,erased_swap (fun _ j ↦ moveFactor L * a j ^ 2 * e)]
  simp only [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
    ← mul_sum,← sum_mul]
  ring

end CoulombBEC
