module

public import CoulombBEC.Tickets

/-!
# Comparison with purely local independent redistributions
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {J : Type} [Fintype J] {L m : ℝ} {r q : J → ℝ}
    {N : ℕ} {M : Torus N → ℝ} {R Q : Torus N → J → ℝ} {X : Torus N}

abbrev Decision (J : Type) := Option (J ⊕ J)

def localMotion (L m : ℝ) (r : J → ℝ) : Decision J → ℝ
  | none => 1 - moveFactor L * m^2
  | some (.inl y) => moveFactor L * m^2 * r y^2
  | some (.inr _) => 0

def draw (R : J → ℝ) (G : Decision J → ℝ) :=
  ∑ y, G (some (.inl y)) * R y^2

theorem local_avg (L m : ℝ) (r : J → ℝ) (G : Decision J → ℝ) :
    ticketAvg (localMotion L m r) G =
      (1-moveFactor L*m^2)*G none + moveFactor L*m^2 * draw r G := by
  simp only [ticketAvg,Fintype.sum_option,Fintype.sum_sum_type,localMotion,mul_zero,
    sum_const_zero,add_zero,draw,mul_left_comm _ (moveFactor L*m^2),← mul_sum]
  ring

theorem local_ticket (hp : moveFactor L*m^2 ≤ 1/2) (hr : ∑ y, r y^2 = 1) :
    Ticket (localMotion L m r) := by
  refine ⟨?_,?_⟩
  · rintro (_|(_|_))
    · show 0 ≤ 1 - moveFactor L*m^2
      linarith
    · exact mul_nonneg (mul_nonneg (moveFactor_pos L).le (sq_nonneg _)) (sq_nonneg _)
    · exact le_rfl
  · simp only [Fintype.sum_option,Fintype.sum_sum_type,localMotion,← mul_sum,hr,
      sum_const_zero,mul_one]
    ring

omit [Fintype J] in
theorem same_stay (ha : moveFactor L * M X ^ 2 ≤ 1/2) :
    moveChoice L M R Q none X ^2 = localMotion L (M X) (R X) none :=
  Real.sq_sqrt (by linarith only [ha])

theorem motion_change (ha : moveFactor L * M X ^ 2 ≤ 1/2)
    {G : Decision J → ℝ} {g : J → ℝ}
    (hl : ∀ y, G (some (.inl y)) = g y) (hr : ∀ y, G (some (.inr y)) = g y) :
    ticketAvg (fun j ↦ moveChoice L M R Q j X ^ 2) G -
      ticketAvg (localMotion L (M X) (R X)) G =
      M X^2 * ((∑ y, g y * Q X y^2) - ∑ y, g y * R X y^2) := by
  simp only [ticketAvg,Fintype.sum_option,Fintype.sum_sum_type,hl,hr,same_stay ha]
  simp only [localMotion,moveChoice,mul_pow,mul_zero,sum_const_zero]
  simp only [mul_left_comm (g _) (L^2),mul_left_comm (g _) (M X^2),
    mul_left_comm (g _) (moveFactor L * M X^2),← mul_sum]
  unfold moveFactor
  ring

end CoulombBEC
