module

public import CoulombBEC.Attenuation

/-!
# Finite averaging and telescoping the energy of distinct pairs
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {p q : J → ℝ}
    {u v : K → ℝ} {H : J → K → ℝ}

def ticketAvg (p : J → ℝ) (g : J → ℝ) := ∑ j, g j * p j

structure Ticket (p : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ p j
  mass : ∑ j, p j = 1

theorem Ticket.squares {p : J → ℝ} (hm : ∑ j, p j^2 = 1) :
    Ticket (fun j ↦ p j^2) := ⟨fun _ ↦ sq_nonneg _,hm⟩

theorem Ticket.mono (hp : Ticket p) {f g : J → ℝ} (he : ∀ j, f j ≤ g j) :
    ticketAvg p f ≤ ticketAvg p g :=
  sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (he j) (hp.nonneg j)

theorem Ticket.const (hp : Ticket p) (c : ℝ) : ticketAvg p (fun _ ↦ c) = c := by
  rw [ticketAvg,← mul_sum,hp.mass,mul_one]

theorem Ticket.le (hp : Ticket p) {g : J → ℝ} {c : ℝ} (he : ∀ j, g j ≤ c) :
    ticketAvg p g ≤ c :=
  (hp.mono he).trans (hp.const c).le

theorem Ticket.bound (hp : Ticket p) {g : J → ℝ} {c : ℝ} (he : ∀ j, |g j| ≤ c) :
    |ticketAvg p g| ≤ c := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul,abs_of_nonneg (hp.nonneg _)]
  exact hp.le he

theorem ticket_add (p : J → ℝ) (f g : J → ℝ) :
    ticketAvg p (fun j ↦ f j + g j) = ticketAvg p f + ticketAvg p g := by
  simp only [ticketAvg,add_mul,sum_add_distrib]

theorem ticket_sub (p : J → ℝ) (f g : J → ℝ) :
    ticketAvg p (fun j ↦ f j - g j) = ticketAvg p f - ticketAvg p g := by
  simp only [ticketAvg,sub_mul,sum_sub_distrib]

theorem ticket_sum {ι : Type} (p : J → ℝ) (s : Finset ι) (f : ι → J → ℝ) :
    ticketAvg p (fun j ↦ ∑ i ∈ s, f i j) = ∑ i ∈ s, ticketAvg p (f i) := by
  simp only [ticketAvg,sum_mul]
  rw [sum_comm]

theorem payoff_flip (p q : J → ℝ) (H G : J → J → ℝ) (he : ∀ i j, H i j = G j i) :
    independentPayoff p q H = independentPayoff q p G := by
  unfold independentPayoff
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [he,mul_comm (p i)]

theorem payoff_avg (p q : J → ℝ) (H : J → J → ℝ) :
    independentPayoff p q H = ticketAvg p (fun i ↦ ticketAvg q (H i)) := by
  simp only [independentPayoff,ticketAvg,sum_mul,mul_assoc,mul_comm (q _)]

end CoulombBEC
