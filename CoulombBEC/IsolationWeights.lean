module

public import CoulombBEC.SpectatorWeights

/-!
# All derivatives of the smooth isolation mask, including one spectator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

def isolationBudget (n : ℕ) := 100000000 * (2^n * (2^n * flatBudget n^2 * inverseBudget n))

def maskBudget (n : ℕ) := chainCost n unitCore (isolationBudget n) * (1 + isolationBudget n)

theorem isolationBudget_nn (n : ℕ) : 0 ≤ isolationBudget n := by
  have := inverseBudget_nn n
  unfold isolationBudget
  positivity

theorem maskBudget_nn (n : ℕ) : 0 ≤ maskBudget n := by
  have h := isolationBudget_nn n
  exact mul_nonneg (chainCost_nn unitCore_flat.toCoreRegular h n) (by positivity)

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}

namespace ScalePoint
variable (x : ScalePoint N) (h : Isolated x.side σ i j x.pos) (hr : x.r = sep x.side i j x.pos)
include h hr

theorem iso_weights (n : ℕ) :
    x.size n (isolation x.side σ i j) ≤ isolationBudget n ∧
      ∀ b : Axis N, b.1 ≠ i → b.1 ≠ j →
      x.mark b n (isolation x.side σ i j) ≤ isolationBudget n * (x.r/sep x.side i b.1 x.pos)^5 := by
  have hf := flatSq_smooth x.hl i j
  have ho := surround_smooth x.hl h.hs i j
  have hw := x.weights_scale ((hf.mul hf).mul ho) (100000000:ℝ) n
  have he := x.flat_size hr n
  have ha := x.surround_size h hr n
  have hp := x.hr
  have hw' : ‖(100000000:ℝ)‖ = 100000000 := Real.norm_of_nonneg (by norm_num)
  have hj := (x.size_mul hf hf n).trans (mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self (x.size_nn _ _) he) (by positivity))
  constructor
  · rw [isolation,hw.1,hw']
    refine (mul_le_mul_of_nonneg_left ((x.size_mul (hf.mul hf) ho n).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hj ha (x.size_nn _ _)
        ((x.size_nn _ _).trans hj)) (by positivity))) (by norm_num : (0:ℝ) ≤ 100000000)).trans_eq ?_
    unfold isolationBudget
    field_simp
  intro b hi hk
  have hz := x.mark_mul hf hf b n
  rw [x.flat_mark_zero i j b hi hk,zero_mul,mul_zero,add_zero,mul_zero] at hz
  have hb := x.mark_mul (hf.mul hf) ho b n
  rw [le_antisymm hz (x.mark_nn _ _ _),zero_mul,zero_add] at hb
  rw [isolation,hw.2,hw']
  refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hj (x.surround_mark h hr b hi hk n) (x.mark_nn _ _ _)
      ((x.size_nn _ _).trans hj)) (by positivity))) (by norm_num : (0:ℝ) ≤ 100000000)).trans_eq ?_
  unfold isolationBudget
  rw [div_pow]
  ring

theorem gate_weights (n : ℕ) :
    x.size n (gate x.side σ i j) ≤ maskBudget n ∧
      ∀ b : Axis N, b.1 ≠ i → b.1 ≠ j →
      x.mark b n (gate x.side σ i j) ≤ maskBudget n * (x.r/sep x.side i b.1 x.pos)^5 := by
  have h₁ := x.iso_weights h hr n
  have h₂ := x.comp_weights unitCore_flat.toCoreRegular (isolation_smooth x.hl h.hs i j) n h₁.1
  have h₃ := isolationBudget_nn n
  have h₄ := chainCost_nn unitCore_flat.toCoreRegular h₃ n
  refine ⟨h₂.1.trans (le_mul_of_one_le_right h₄ (by linarith)),fun b hi hj ↦ ?_⟩
  rw [maskBudget,mul_assoc]
  have hs := sep_nn x.hl i b.1 x.pos
  have hu := x.hr
  exact (h₂.2 b).trans (mul_le_mul_of_nonneg_left ((h₁.2 b hi hj).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))) h₄)

end ScalePoint

end CoulombBEC
