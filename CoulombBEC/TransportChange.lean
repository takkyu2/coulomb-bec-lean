module

public import CoulombBEC.ReferenceMotion
public import CoulombBEC.TicketPairs

/-!
# Network summation eliminates the unknown exterior field
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {I J : Type} [Fintype I] [Fintype J]
    {P : J → J → ℝ} {f : J → ℝ} {A : Torus N → I → ℝ} {R : Torus N → I → J → ℝ}
variable [DecidableEq J] {B L : ℝ} {X : Torus N} {m : I → ℝ}
variable {G : I → Decision J → ℝ} {k : J → ℝ}

def movedLaw (P : J → J → ℝ) (f : J → ℝ) (A : Torus N → I → ℝ)
    (R : Torus N → I → J → ℝ) (L : ℝ) (X : Torus N) (i : I) (w : Decision J) :=
  allocate P f A R L i w X ^ 2

def nearbyLaw (P : J → J → ℝ) (f : J → ℝ) (A : Torus N → I → ℝ)
    (R : Torus N → I → J → ℝ) (L : ℝ) (X : Torus N) (i : I) :=
  localMotion L (labelAt P f A R i X) (R X i)

namespace TapFamily
variable (n : TapFamily ℓ P f A R)
include n

theorem deposit (X : Torus N) (y : J) :
    placedMass f (nodeAt P f A R X) * deliverAt P f A R X y^2 =
      f y * (1-nodeAt P f A R X y) := by
  rw [deliverAt,nodeAt,delivery_sq (n.net X).source (fun z ↦ ((n.net X).strict z).2)
    (n.net X).outgoing,mul_div_cancel₀ _ (n.net X).outgoing.ne']

theorem withdraw (X : Torus N) (y : J) :
    ∑ i, labelAt P f A R i X^2 * R X i y^2 =
      tapAction (A X) (R X) (nodeAt P f A R X) y := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [n.mark_sq]
  ring

theorem one_row (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2)
    (hl : ∀ i y, G i (some (.inl y)) = k y) (hr : ∀ i y, G i (some (.inr y)) = k y)
    (i : I) :
    ticketAvg (movedLaw P f A R L X i) (G i) - ticketAvg (nearbyLaw P f A R L X i) (G i) =
      ∑ y, k y * (labelAt P f A R i X^2 * deliverAt P f A R X y^2 -
        labelAt P f A R i X^2 * R X i y^2) := by
  unfold movedLaw nearbyLaw allocate
  rw [motion_change (R:=fun Y ↦ R Y i) (Q:=deliverAt P f A R) (n.mark_le ht i X) (hl i) (hr i)]
  simp only [mul_sub,sum_sub_distrib,mul_sum,mul_left_comm (k _) (labelAt P f A R i X^2)]

theorem rows (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2)
    (hl : ∀ i y, G i (some (.inl y)) = k y) (hr : ∀ i y, G i (some (.inr y)) = k y)
    (X : Torus N) :
    (∑ i, (ticketAvg (movedLaw P f A R L X i) (G i) -
      ticketAvg (nearbyLaw P f A R L X i) (G i))) =
      ∑ y, nodeAt P f A R X y * networkL P k y := by
  simp only [n.one_row ht hl hr]
  rw [sum_comm,network_exchange (n.net X).symm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← mul_sum,sum_sub_distrib,n.withdraw,← sum_mul,n.squared,n.deposit]
  exact congrArg (k y * ·) ((n.net X).imbalance y)

end TapFamily

namespace TapFamily
variable (n : TapFamily ℓ P f A R)
include n

theorem no_self [DecidableEq I] (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2)
    (hl : ∀ i y, G i (some (.inl y)) = k y) (hr : ∀ i y, G i (some (.inr y)) = k y)
    (hk : ∀ y, |k y| ≤ B) (X : Torus N) (j : I) :
    (∑ i ∈ univ.erase j, (ticketAvg (movedLaw P f A R L X i) (G i) -
      ticketAvg (nearbyLaw P f A R L X i) (G i))) ≤
      (∑ y, nodeAt P f A R X y * networkL P k y) + 2*B * labelAt P f A R j X ^ 2 := by
  rw [sum_erase_eq_sub (mem_univ j),n.rows ht hl hr]
  have ha := (Ticket.squares (n.sent X)).bound hk
  have hb := (Ticket.squares ((n.net X).mass j)).bound hk
  have he := (abs_le.mp ha).1
  have hf := (abs_le.mp hb).2
  unfold movedLaw allocate nearbyLaw
  rw [motion_change (R:=fun Y ↦ R Y j) (Q:=deliverAt P f A R) (n.mark_le ht j X) (hl j) (hr j)]
  unfold ticketAvg at he hf
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (labelAt P f A R j X)),
    mul_le_mul_of_nonneg_left hf (sq_nonneg (labelAt P f A R j X))]

end TapFamily

end CoulombBEC
