module

public import CoulombBEC.TicketPairs
public import CoulombBEC.ReferenceMotion

/-!
# A simultaneous zero-mass change of many local sampling laws
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J Q Ω : Type} [Fintype I] [Fintype J] [Fintype Q] [Fintype Ω]
    {p r : Ω → ℝ} {a : Q → ℝ} {D : Q → J → ℝ} {m : ℝ} {U V : J → ℝ}

def pulse (D : Q → J → ℝ) (q : Q) (g : Decision J → ℝ) :=
  ∑ y, g (some (.inl y)) * D q y

def Rebalance (m : ℝ) (U V : J → ℝ) (a : Q → ℝ) (D : Q → J → ℝ) : Prop :=
  ∀ y, m^2 * (U y ^ 2 - V y ^ 2) = -(∑ q, a q * D q y)

theorem Rebalance.impact (h : Rebalance m U V a D) (g : Decision J → ℝ) :
    ticketAvg (localMotion 0 m U) g - ticketAvg (localMotion 0 m V) g =
      -(∑ q, a q * pulse D q g) := by
  rw [local_avg,local_avg,add_sub_add_left_eq_sub,show moveFactor 0 = 1 by norm_num [moveFactor],
    one_mul,← mul_sub,draw,draw,← sum_sub_distrib,mul_sum]
  simp only [pulse,mul_sum]
  conv_rhs => arg 1; rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← mul_sub,mul_left_comm,h y,mul_neg,mul_sum]
  exact congrArg Neg.neg (sum_congr rfl fun _ _ ↦ by ring)

variable {P R : I → Ω → ℝ} {H : I → I → Ω → Ω → ℝ}
    {W : I → Q → Ω → ℝ} {A : I → Q → ℝ}

def totalPulse (A : I → Q → ℝ) (q : Q) := ∑ i, A i q

theorem probe_remainder [DecidableEq I]
    (h : ∀ i j v, ticketAvg (P j) (H i j v) - ticketAvg (R j) (H i j v) =
      -(∑ q, A j q * W i q v)) (i : I) (v : Ω) :
    rowChange H P R i v = ∑ q, (A i q - totalPulse A q) * W i q v := by
  simp only [rowChange,h,sum_neg_distrib]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← sum_mul,sum_erase_eq_sub (mem_univ _),totalPulse]
  ring

theorem changed_average [DecidableEq I]
    (h : ∀ i j v, ticketAvg (P j) (H i j v) - ticketAvg (R j) (H i j v) =
      -(∑ q, A j q * W i q v)) (i : I) (p : Ω → ℝ) :
    ticketAvg p (rowChange H P R i) =
      ∑ q, (A i q - totalPulse A q) * ticketAvg p (W i q) := by
  simp only [ticketAvg,probe_remainder h,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end CoulombBEC
