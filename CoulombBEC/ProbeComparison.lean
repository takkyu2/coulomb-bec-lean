module

public import CoulombBEC.ProbeBill

/-!
# Keeping all cross terms when moving many labels simultaneously
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J Q : Type} [Fintype I] [Fintype J] [Fintype Q]
    {P R : I → J → ℝ} {H : I → I → Decision J → Decision J → ℝ}
    {W : I → Q → Decision J → ℝ} {A δ : I → Q → ℝ}
    {B d : ℝ} {D : Q → Q → ℝ} {e : Q → J → ℝ} {M : I → ℝ}

def deployed (M : I → ℝ) (R : I → J → ℝ) (i : I) := localMotion 0 (M i) (R i)
def atSource (W : I → Q → Decision J → ℝ) (i : I) (q : Q) := W i q none

omit [Fintype I] in
theorem probe_normal (hp : ∀ i, M i ^2 ≤ 1/2)
    (hr : ∀ i, ∑ y, R i y^2 = 1) (i : I) : Ticket (deployed M R i) :=
  local_ticket (by simpa [moveFactor] using hp i) (hr i)

omit [Fintype I] [Fintype Q] in
theorem probe_main (hp : ∀ i, M i ^2 ≤ 1/2)
    (hx : ∀ i q, |draw (R i) (W i q) - W i q none| ≤ δ i q) (i : I) (q : Q) :
    |ticketAvg (deployed M R i) (W i q) - atSource W i q| ≤ δ i q := by
  rw [deployed,local_avg,show moveFactor 0 = 1 by norm_num [moveFactor],one_mul,atSource,
    show (1-M i^2)*W i q none + M i^2 * draw (R i) (W i q) - W i q none =
      M i^2 * (draw (R i) (W i q) - W i q none) by ring,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hp i])).trans (hx i q)

theorem probe_comparison [DecidableEq I]
    (hs : ∀ i j v w, H i j v w = H j i w v) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (hp : ∀ i, M i ^2 ≤ 1/2) (hr : ∀ i, ∑ y, R i y^2 = 1) (ht : ∀ i, ∑ y, P i y^2 = 1)
    (h : ∀ i, Rebalance (M i) (P i) (R i) (A i) e)
    (ha : ∀ q, ∑ i, |A i q| ≤ d)
    (hf : ∀ i j q v, pulse e q (H i j v) = W i q v)
    (hw : ∀ i q v, |W i q v| ≤ B)
    (hx : ∀ i q, |draw (R i) (W i q) - W i q none| ≤ δ i q)
    (hy : ∀ i q r, |pulse e r (W i q)| ≤ D q r)
    (hn : ∀ q r, 0 ≤ D q r) :
    rowInteraction H (deployed M P) (deployed M P) ≤
      rowInteraction H (deployed M R) (deployed M R) +
        2 * (probeBudget δ D B d - probeBenefit A (atSource W)) := by
  have hx' := probe_main hp hx
  have he (i j v) : ticketAvg (deployed M P j) (H i j v) -
      ticketAvg (deployed M R j) (H i j v) = -(∑ q, A j q * W i q v) := by
    simpa only [hf,deployed] using (h j).impact (H i j v)
  refine le_trans (rowInteraction_le (C:=probeBill A (atSource W) δ D B d) hs
    (fun i ↦ probeBill_avg he ha hw i (probe_normal hp ht i) ?_)
    (fun i ↦ probeBill_avg he ha hw i (probe_normal hp hr i) ?_))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (probeBill_sum hd hb ha hn) zero_le_two))
  · intro q
    refine (abs_sub_le _ (ticketAvg (deployed M R i) (W i q)) _).trans ?_
    rw [deployed,deployed,(h i).impact,abs_neg,probeShift,add_comm (δ i q)]
    refine add_le_add ((abs_sum_le_sum_abs ..).trans
      (sum_le_sum fun r _ ↦ ?_)) (hx' i q)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy i q r) (abs_nonneg _)
  intro q
  exact (hx' i q).trans (le_add_of_nonneg_right
    (sum_nonneg fun r _ ↦ mul_nonneg (abs_nonneg _) (hn _ r)))

end CoulombBEC
