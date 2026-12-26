module

public import CoulombBEC.InteriorDetour

/-!
# Total mass three for the endpoint and hard-ceiling rejection test
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Detour

variable {n m : ℕ} [NeZero n]

def threshold (n m : ℕ) (i : ZMod n) :=
  (1:ℝ)/n + (if i = 0 then 1 else 0) + (if i = ↑(m-1) then 1 else 0)

theorem threshold_pos (m : ℕ) (i : ZMod n) : 0 < threshold n m i := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold threshold
  split_ifs <;> positivity

theorem threshold_sum (m : ℕ) : (∑ i, threshold n m i) = 3 := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  simp only [threshold,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,ZMod.card,
    sum_ite_eq',mem_univ,↓reduceIte]
  field_simp
  norm_num

omit [NeZero n] in
theorem suitable_of_small (hn : 8 ≤ n) {H U : ZMod n → ℕ}
    (hp : Roof.Lipschitz H) (hu : ∀ i, H i ≤ U i)
    (hx : ∀ i, ¬ (0 < U i ∧ 1 ≤ threshold n m i * (U i:ℝ)^2)) :
    Suitable m H := by
  have he (i) : threshold n m i * (U i:ℝ)^2 < 1 := by
    by_cases hh : 0 < U i
    · exact lt_of_not_ge fun h ↦ hx i ⟨hh,h⟩
    rw [Nat.eq_zero_of_not_pos hh]
    norm_num
  have hd : (0:ℝ) ≤ 1/n := by positivity
  have hz (i) (h : 1 ≤ threshold n m i) : H i = 0 := by
    by_contra hh
    have ha : (1:ℝ) ≤ U i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hh).trans (hu i)
    exact (he i).not_ge (one_le_mul_of_one_le_of_one_le h (one_le_pow₀ ha))
  refine ⟨hp,hz 0 ?_,hz (↑(m-1)) ?_,?_⟩
  · simp only [threshold,↓reduceIte]
    split_ifs <;> linarith only [hd]
  · simp only [threshold,↓reduceIte]
    split_ifs <;> linarith only [hd]
  intro i
  by_contra! hh
  have hh' := hu i
  have hb : (n:ℝ) ≤ (U i:ℝ)^2 := by
    have : n ≤ (U i)^2 := by nlinarith only [show 4 ≤ U i by omega,show n ≤ 2*U i+1 by omega]
    exact_mod_cast this
  have ha : (1:ℝ)/n ≤ threshold n m i := by unfold threshold; split_ifs <;> linarith
  apply (he i).not_ge
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  rw [one_div,← div_eq_inv_mul,one_le_div (by positivity)]
  exact hb

end Detour

end CoulombBEC
