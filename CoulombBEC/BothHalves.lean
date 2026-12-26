module

public import CoulombBEC.PinTest

/-!
# An elementary product majorant for a singular additive functional on a bridge
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {n : ℕ} {m : ℕ+} {C s : ℝ}

theorem both_halves (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) ≤ (∑ i ∈ halfTimes n, f (timeOf false i)) +
      ∑ i ∈ halfTimes n, f (timeOf true i) := by
  simp only [halfTimes,sum_filter,timeOf,Bool.false_eq_true,ite_false,ite_true]
  have he := Fintype.sum_equiv Fin.revPerm
    (fun i : Fin n ↦ if 2*(i.rev.val+1) ≤ n+1 then f i else 0)
    (fun i ↦ if 2*(i.val+1) ≤ n+1 then f i.rev else 0) (fun i ↦ by simp)
  rw [← he,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hh := half_covers i
  simp only [halfTimes,mem_filter,mem_univ,true_and] at hh
  split_ifs <;> first | linarith only [hf i] | tauto

theorem log_linear {x : ℝ} (h : 0 ≤ x) : x ≤ log (1+x) + x^2 := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one h
  refine le_trans ?_ (add_le_add (one_sub_inv_le_log_of_pos hp) le_rfl)
  rw [sub_add_eq_add_sub,le_sub_comm,← one_div,div_le_iff₀ hp]
  nlinarith only [pow_nonneg h 3]

theorem halves_log {G : Fin n → Cell m.val → ℝ} (hc : 0 < C) (hs : 0 < s)
    (hg : ∀ i a, 0 ≤ G i a) (x : Fin (n+1) → Cell m.val) :
    bridgeRate C * (∑ i, s * sampledValue G x i) ≤
      log (tubeProduct C s G false x) + log (tubeProduct C s G true x) +
        bridgeRate C ^ 2 * (∑ i, (s * sampledValue G x i)^2) := by
  have hb := bridgeRate_pos hc
  let t := fun i ↦ bridgeRate C * s * sampledValue G x i
  have ht (i) : 0 ≤ t i := mul_nonneg (mul_pos hb hs).le (hg _ _)
  have h₁ := sum_le_sum (s:=univ) fun i _ ↦ log_linear (ht i)
  rw [sum_add_distrib] at h₁
  have h₂ := both_halves (fun i ↦ log (1+t i)) (fun i ↦
    log_nonneg (le_add_of_nonneg_right (ht i)))
  have hh (d) : log (tubeProduct C s G d x) =
      ∑ i ∈ halfTimes n, log (1+t (timeOf d i)) :=
    log_prod fun i _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (ht (timeOf d i))).ne'
  rw [hh,hh]
  refine (le_of_eq ?_).trans (h₁.trans (add_le_add h₂ (le_of_eq ?_)))
  · simp only [t,mul_sum,mul_assoc]
  · simp only [t,mul_sum,mul_pow,mul_assoc]

end CoulombBEC
