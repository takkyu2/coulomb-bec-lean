module

public import CoulombBEC.PathMeasure

/-!
# Stability of the two endpoint factors in path integrals
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N n : ℕ} {F G : FieldFn N} {δ : ℝ}

def endPair (F : FieldFn N) (X : History N n) :=
  ‖F (X 0)‖ * ‖F (X (Fin.last (n+1)))‖

theorem time_pair_int (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (i j : Fin (n+2)) :
    Integrable (fun X : History N n ↦ ‖F (X i)‖ * ‖G (X j)‖) volume :=
  (hf.norm.comp_measurePreserving (time_sample N i)).integrable_mul
    (hg.norm.comp_measurePreserving (time_sample N j))

theorem time_pair_bound (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (hδ : 0 < δ) (h₁ : waveSize F ≤ δ) (h₂ : normSq G = 1) (i j : Fin (n+2)) :
    (∫ X : History N n, ‖F (X i)‖ * ‖G (X j)‖) ≤ δ := by
  have hi := time_sq_int hf i
  have hj := (time_sq_int hg j).const_mul (δ^2)
  have hp := integral_mono ((time_pair_int hf hg i j).const_mul (2*δ))
    (hi.add hj) (fun X ↦ by
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (‖F (X i)‖ - δ * ‖G (X j)‖)])
  simp only [Pi.add_apply] at hp
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,time_sq hf,time_sq hg,
    ← waveSize_sq,h₂] at hp
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two hδ)
  linarith only [hp,pow_le_pow_left₀ (waveSize_nn _) h₁ 2]

theorem endPair_int (hf : MemLp F 2 volume) :
    Integrable (endPair (n:=n) F) volume :=
  time_pair_int hf hf _ _

theorem endPair_bound (hf : MemLp F 2 volume) (hF : normSq F = 1) :
    (∫ X : History N n, endPair F X) ≤ 1 :=
  time_pair_bound hf hf zero_lt_one (by simp [waveSize,hF]) hF _ _

theorem endPair_diff (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (hF : normSq F = 1) (hG : normSq G = 1) (hδ : 0 < δ) (h : waveSize (F-G) ≤ δ) :
    (∫ X : History N n, |endPair F X - endPair G X|) ≤ 2*δ := by
  let i : Fin (n+2) := 0
  let j := Fin.last (n+1)
  have hi := time_pair_int (hf.sub hg) hf i j
  have hj := time_pair_int (hf.sub hg) hg j i
  have h₁ := endPair_int (n:=n) hf
  have h₂ := endPair_int (n:=n) hg
  refine (integral_mono (h₁.sub h₂).abs (hi.add hj) ?_).trans ?_
  · intro X
    change |‖F (X i)‖ * ‖F (X j)‖ - ‖G (X i)‖ * ‖G (X j)‖| ≤
      ‖F (X i)-G (X i)‖ * ‖F (X j)‖ + ‖F (X j)-G (X j)‖ * ‖G (X i)‖
    refine (abs_sub_le _ (‖G (X i)‖ * ‖F (X j)‖) _).trans ?_
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (norm_nonneg (F (X j))),
      abs_of_nonneg (norm_nonneg (G (X i))),mul_comm ‖G (X i)‖]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (norm_nonneg _))
  · simp only [Pi.add_apply]
    rw [integral_add hi hj,two_mul]
    exact add_le_add (time_pair_bound (hf.sub hg) hf hδ h hF i j)
      (time_pair_bound (hf.sub hg) hg hδ h hG j i)

end CoulombBEC
