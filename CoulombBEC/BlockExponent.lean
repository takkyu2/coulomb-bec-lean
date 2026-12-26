module

public import CoulombBEC.TrackSteps
public import CoulombBEC.TripEntropy

/-!
# Dyadic Gaussian decay including the cost of a pinned terminal displacement
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {T D : ℕ} {s τ B L : ℝ}

theorem ClockBlock.time_identity (e : ClockBlock D) (h : T = 2^D) (ht : T*s = τ) :
    (2:ℝ)^e.level * ((e.steps:ℝ)*s) = τ := by
  have hh : (2:ℝ)^e.level * (e.steps:ℝ) = T := by exact_mod_cast e.partition.trans h.symm
  rw [← mul_assoc,hh,ht]

theorem ClockBlock.proper (e : ClockBlock D) (h : T = 2^D) (he : e.level ≠ 0) :
    2*e.steps ≤ T := by
  refine (Nat.mul_le_mul_right e.steps ?_).trans_eq (e.partition.trans h.symm)
  exact (show 2 = (2:ℕ)^1 by norm_num).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

def pinPrice (B τ : ℝ) := B^2 / (65536*τ)

theorem step_decay (n : ℕ) (hτ : 0 < τ) (hb : 1 ≤ B)
    (ht : 131072*L*τ ≤ 1) (hs : 2^n * s = τ) :
    L * (n+1) + (if n = 0 then 0 else pinPrice B τ) ≤
      (8*s)⁻¹ * (B*tripScale n)^2 := by
  have hB : 1 ≤ B^2 := one_le_pow₀ hb
  have hp : 0 < s := pos_of_mul_pos_right (hs.symm ▸ hτ) (by positivity)
  have hx : (8*s)⁻¹ * (B*tripScale n)^2 =
      B^2 * (2^n * tripScale n ^ 2) / (8*τ) := by
    rw [← hs]
    field_simp
  rw [hx]
  by_cases hn : n = 0
  · subst n
    norm_num [tripScale]
    field_simp
    linarith only [ht,hB]
  rw [ite_eq_right hn]
  have hg : 2^n * tripScale n ^ 2 = (9/8:ℝ)^n / 1024 := by
    rw [tripScale,ite_eq_right hn,clockScale,div_pow,← pow_mul,mul_comm n,pow_mul,← mul_div_assoc,
      ← mul_pow]
    norm_num
  have ha : 1 + (n:ℝ)/8 ≤ (9/8:ℝ)^n := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/8 by norm_num) n
    norm_num at hh
    linarith only [hh]
  rw [hg,pinPrice]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (n:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left ha (sq_nonneg B),
    mul_le_mul_of_nonneg_right hB (show 0 ≤ (n:ℝ)+1 by positivity),hB]

end CoulombBEC
