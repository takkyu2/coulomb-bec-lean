module

public import CoulombBEC.DetourDistance

/-!
# A common separation at both tagged ends, extended to intermediate levels
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Curve

variable {b : Box} {D : ℝ} {m : ℕ} (P Q : Curve b D m)

def gap (i : ℕ) := spatial b (P.loc i) (Q.loc i)
def endGap := min (P.gap Q 0) (min (P.gap Q (m+1)) ((m:ℝ)+1))
def rim (m i : ℕ) := min i (m+1-i)
def sep (i : ℕ) := min (P.gap Q i) (P.endGap Q + (rim m i:ℝ))
def score := decay 1 (P.endGap Q) + ∑ i ∈ range (m+2), decay 2 (P.sep Q i)

theorem gap_nn (i : ℕ) : 0 ≤ P.gap Q i := spatial.nn ..
theorem endGap_nn : 0 ≤ P.endGap Q :=
  le_min (P.gap_nn Q 0) (le_min (P.gap_nn Q _) (by positivity))

theorem sep_nn (i : ℕ) : 0 ≤ P.sep Q i :=
  le_min (P.gap_nn Q _) (add_nonneg (P.endGap_nn Q) (Nat.cast_nonneg _))

theorem sep_le (i : ℕ) : P.sep Q i ≤ P.gap Q i := min_le_left ..
theorem sep_start : P.sep Q 0 = P.endGap Q := by
  simp only [sep,rim,Nat.zero_min,Nat.cast_zero,add_zero]
  exact min_eq_right (min_le_left ..)

theorem sep_end : P.sep Q (m+1) = P.endGap Q := by
  simp only [sep,rim,tsub_self,Nat.min_zero,Nat.cast_zero,add_zero]
  exact min_eq_right ((min_le_right ..).trans (min_le_left ..))

theorem gap_flip : P.gap Q = Q.gap P := funext fun _ ↦ spatial.flip ..
theorem endGap_flip : P.endGap Q = Q.endGap P := by rw [endGap,endGap,P.gap_flip]
theorem sep_flip : P.sep Q = Q.sep P := by
  funext i
  rw [sep,sep,P.gap_flip,P.endGap_flip]

theorem score_flip : P.score Q = Q.score P := by rw [score,score,P.endGap_flip,P.sep_flip]

theorem score_pos : 0 < P.score Q :=
  add_pos_of_pos_of_nonneg (decay.pos _ (P.endGap_nn Q))
    (sum_nonneg (fun _ _ ↦ (decay.pos _ (P.sep_nn Q _)).le))

theorem sep_lip {i k : ℕ} (hi : i ≤ m+1) (hk : k ≤ m+1) :
    P.sep Q i ≤ P.sep Q k + 2*D*(Nat.dist i k:ℝ) := by
  rw [sep,sep,← min_add_add_right]
  refine le_min ((min_le_left ..).trans ?_) ((min_le_right ..).trans ?_)
  · unfold gap
    linarith only [spatial.shift b (P.loc i) (Q.loc i) (P.loc k) (Q.loc k),
      P.upper hi hk,Q.upper hi hk]
  have hh : rim m i ≤ rim m k + i.dist k := by unfold rim Nat.dist; omega
  have hu : (rim m i : ℝ) ≤ rim m k + (Nat.dist i k:ℝ) := by exact_mod_cast hh
  linarith only [hu,mul_le_mul_of_nonneg_right (show 1 ≤ 2*D by linarith only [P.pace])
    (Nat.cast_nonneg (Nat.dist i k))]

theorem sep_cross {P Q : Curve b D m} (h : P.Together Q)
    {i k : ℕ} (hi : i ≤ m+1) (hk : k ≤ m+1) :
    P.sep Q i ≤ (1+D)*spatial b (P.loc i) (Q.loc k) := by
  have he := (P.sep_le Q i).trans (P.offdiag Q hi hk)
  linarith only [he,mul_le_mul_of_nonneg_left (h i k hi hk) (zero_le_one.trans P.pace)]

end Curve

end CoulombBEC
