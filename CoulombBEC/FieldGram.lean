module

public import CoulombBEC.HeatWindow
public import CoulombBEC.PairCurrent

/-!
# Fourier superposition of differently tagged test functions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {s : Finset (Config N)} {i j : Fin N}

theorem short_sum (hℓ : 0 < ℓ) : Summable (shortHeat ℓ 1) :=
  ((profileW_sum hℓ).mul_left 4).of_nonneg_of_le
    (fun p ↦ (div_nonneg (profileW_pos ℓ p).le (by norm_num : (0:ℝ) ≤ 4)).trans
      (shortHeat_comp hℓ p).1)
    (fun p ↦ (shortHeat_comp hℓ p).2)

theorem short_upper (hℓ : 0 < ℓ) :
    (∑' p, shortHeat ℓ 1 p) ≤ 4 * (1 + ℓ ^ 3 * shellConstant) := by
  refine Real.tsum_le_of_sum_le (fun p ↦ (div_nonneg (profileW_pos ℓ p).le
    (by norm_num : (0:ℝ) ≤ 4)).trans (shortHeat_comp hℓ p).1) fun t ↦ ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_sq_sum hℓ t) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  exact sum_le_sum fun p _ ↦ (shortHeat_comp hℓ p).2

@[simp] theorem short_neg (ℓ : ℝ) (p : Wave) : shortHeat ℓ 1 (-p) = shortHeat ℓ 1 p := by
  simp [shortHeat]

theorem pair_short_swap (s : Finset (Config N)) (ℓ : ℝ) (i j : Fin N) (f g : Amp N) :
    pairMatrix s (shortHeat ℓ 1) i j f g = pairMatrix s (shortHeat ℓ 1) i j g f := by
  unfold pairMatrix
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases he : spectator i j y = spectator i j x
  · rw [ite_eq_left he,ite_eq_left he.symm,← neg_sub (y i) (x i),short_neg,mul_comm (f y)]
  rw [ite_eq_right he,ite_eq_right (Ne.symm he)]

theorem pair_reverse (hf : OnCore s f) (hij : i ≠ j) (u : Wave → ℝ) :
    pairMatrix s u i j f f = pairMatrix s u j i f f := by
  apply (pair_matrix_sum hf hf hij u).unique
  refine (pair_matrix_sum hf hf hij.symm u).congr_fun fun p ↦ ?_
  rw [show transfer j i p = -transfer i j p by simp [transfer],corr_neg]

theorem pair_short_cross (hℓ : 0 < ℓ) (hg : OnCore s g) (hij : i ≠ j) (f : Amp N) :
    2 * pairMatrix s (shortHeat ℓ 1) i j f g ≤
    pairMatrix s (shortHeat ℓ 1) i j f f + pairMatrix s (shortHeat ℓ 1) j i g g := by
  have hu := (shortHeat_bounds hℓ s i j (f-g)).1
  have he : pairMatrix s (shortHeat ℓ 1) i j (f-g) (f-g) =
      pairMatrix s (shortHeat ℓ 1) i j f f + pairMatrix s (shortHeat ℓ 1) i j g g -
      pairMatrix s (shortHeat ℓ 1) i j f g - pairMatrix s (shortHeat ℓ 1) i j g f := by
    simp only [pairMatrix,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    simp only [Pi.sub_apply]
    split <;> ring
  rw [pair_short_swap s ℓ i j g f,pair_reverse hg hij] at he
  linarith

theorem synth_square {v : Fin N → Amp N} (hv : ∀ i, Domain ℓ (v i)) (p : Wave) :
    mass (synth v p) = ∑ i, ∑ j, corr (v i) (v j) (transfer i j p) := by
  have hd (i) := (hv i).move (-kick i p)
  have hs : Domain ℓ (synth v p) := Domain.sum _ fun i _ ↦ hd i
  unfold synth at hs
  rw [← dot_self,synth,dot_sum _ hs (fun j _ ↦ hd j),sum_comm (f := fun i j ↦
    corr (v i) (v j) (transfer i j p))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [dot_swap,dot_sum _ (hd j) (fun i _ ↦ hd i)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dot_swap,dot_move,corr_dot,show -kick j p - -kick i p = transfer i j p by
    unfold transfer; abel]

end CoulombBEC
