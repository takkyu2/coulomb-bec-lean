module

public import CoulombBEC.HalfTails

/-!
# Finite geometric majorants extending past the diameter of the torus
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ℓ r s K : ℝ} {m L : ℕ}

def blockPrice (m n : ℕ) : ℝ := 1 / ((4^n)^m * 2^n)

theorem blockPrice_pos (m n : ℕ) : 0 < blockPrice m n := by
  unfold blockPrice; positivity

theorem halfTail_mass (hK : 0 ≤ K) {G : ℕ → ℝ}
    (he : ∀ n, G n ≤ K * (4 ^ (n + 1)) ^ m) (L : ℕ) :
    ∑ n ∈ range L, blockPrice m n * G n ≤ 2*K*4^m := by
  have hg : ∑ n ∈ range L, (1/2:ℝ)^n ≤ 2 := by
    linarith only [geom_sum_mul (1/2:ℝ) L,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) L]
  refine le_trans ?_ (show (K*4^m)*(∑ n ∈ range L, (1/2:ℝ)^n) ≤ 2*K*4^m by
    linarith only [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ K*4^m)])
  rw [mul_sum]
  refine sum_le_sum fun n _ ↦ (mul_le_mul_of_nonneg_left (he n)
    (blockPrice_pos m n).le).trans_eq ?_
  rw [blockPrice,pow_succ,mul_pow,div_pow,one_pow]
  field_simp

theorem halfTail_block (hl : 0 < ℓ) (hL : 1 + ℓ < 4^L) (m : ℕ) (z : Site) :
    halfTail m (siteRadius ℓ z) ≤ ∑ n ∈ range L,
      blockPrice m n * reached ℓ (4 ^ (n + 1)) z := by
  have ht : 1 ≤ 1+siteRadius ℓ z := le_add_of_nonneg_right (radius_nn hl z)
  obtain ⟨n,hn,hx⟩ := exists_nat_pow_near ht (by norm_num : (1:ℝ)<4)
  have hn' : n ∈ range L := mem_range.mpr ((pow_lt_pow_iff_right₀
    (by norm_num : (1:ℝ)<4)).mp (hn.trans_lt ((add_le_add le_rfl
      (radius_diameter hl z)).trans_lt hL)))
  refine le_trans ?_ (single_le_sum
    (f:=fun n ↦ blockPrice m n * reached ℓ (4 ^ (n + 1)) z)
    (fun i _ ↦ mul_nonneg (blockPrice_pos m i).le (reached_nn _ _ _)) hn')
  rw [reached,ite_eq_left (by linarith only [hx]),mul_one,halfTail,blockPrice]
  have he : (2:ℝ)^n ≤ Real.sqrt (1+siteRadius ℓ z) := by
    refine (Real.le_sqrt (by positivity) (zero_le_one.trans ht)).mpr ?_
    rwa [← pow_mul,mul_comm n, pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul
    (pow_le_pow_left₀ (by positivity) hn _) he (by positivity) (pow_nonneg (zero_le_one.trans ht) _))

end CoulombBEC
