module

public import CoulombBEC.ProbeRow

/-!
# No extensive error from diagonal subtraction or interactions between probes
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I Q Ω : Type} [Fintype I] [Fintype Q] [Fintype Ω]
    {P R : I → Ω → ℝ} {H : I → I → Ω → Ω → ℝ}
    {W : I → Q → Ω → ℝ} {A δ : I → Q → ℝ} {U : I → Q → ℝ} {B d : ℝ}
    {D : Q → Q → ℝ}

def probeShift (A : I → Q → ℝ) (δ : I → Q → ℝ) (D : Q → Q → ℝ) (i : I) (q : Q) :=
  δ i q + ∑ r, |A i r| * D q r

def probeBill (A U δ : I → Q → ℝ) (D : Q → Q → ℝ) (B d : ℝ) (i : I) :=
  ∑ q, (B * |A i q| + d * probeShift A δ D i q - totalPulse A q * U i q)

def probeBenefit (A U : I → Q → ℝ) := ∑ q, totalPulse A q * ∑ i, U i q

def probeBudget (δ : I → Q → ℝ) (D : Q → Q → ℝ) (B d : ℝ) :=
  B*d*(Fintype.card Q:ℝ) + d*((∑ i, ∑ q, δ i q) + d*∑ q, ∑ r, D q r)

theorem probeBill_sum (hd : 0 ≤ d) (hb : 0 ≤ B) (ha : ∀ q, ∑ i, |A i q| ≤ d)
    (hn : ∀ q r, 0 ≤ D q r) :
    ∑ i, probeBill A U δ D B d i ≤ probeBudget δ D B d - probeBenefit A U := by
  have he (q : Q) : ∑ i, probeShift A δ D i q ≤ (∑ i, δ i q) + d * ∑ r, D q r := by
    simp only [probeShift,sum_add_distrib]
    rw [sum_comm (f:=fun i r ↦ |A i r| * D q r),mul_sum]
    refine add_le_add le_rfl (sum_le_sum fun r _ ↦ ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ha r) (hn q r)
  unfold probeBill
  rw [sum_comm]
  have hh := sum_le_sum (s:=univ) fun q _ ↦ sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left (ha q) hb)
      (mul_le_mul_of_nonneg_left (he q) hd)) (le_refl (totalPulse A q * ∑ i, U i q))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  rw [probeBudget,probeBenefit,sum_comm (f:=δ),mul_comm (B*d)]
  rw [mul_left_comm B (Fintype.card Q : ℝ) d] at hh
  exact hh

theorem probeBill_avg [DecidableEq I]
    (h : ∀ i j v, ticketAvg (P j) (H i j v) - ticketAvg (R j) (H i j v) =
      -(∑ q, A j q * W i q v)) (ha : ∀ q, ∑ i, |A i q| ≤ d)
    (hw : ∀ i q v, |W i q v| ≤ B) (i : I) {p : Ω → ℝ} (hp : Ticket p)
    (hc : ∀ q, |ticketAvg p (W i q) - U i q| ≤ probeShift A δ D i q) :
    ticketAvg p (rowChange H P R i) ≤ probeBill A U δ D B d i := by
  rw [changed_average h]
  refine sum_le_sum fun q _ ↦ ?_
  have hh : |totalPulse A q| ≤ d := (abs_sum_le_sum_abs ..).trans (ha q)
  have hx := (le_abs_self (A i q * ticketAvg p (W i q))).trans
    ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (hp.bound (hw i q)) (abs_nonneg _)))
  have hy := (neg_le_abs (totalPulse A q * (ticketAvg p (W i q)-U i q))).trans
    ((abs_mul ..).trans_le (mul_le_mul hh (hc q) (abs_nonneg _)
      ((abs_nonneg _).trans hh)))
  linarith only [hx,hy]

end CoulombBEC
