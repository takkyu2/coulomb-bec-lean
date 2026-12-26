module

public import CoulombBEC.LabelBound
public import CoulombBEC.PairSeries

/-!
# Trace positivity for the exact point Hamiltonian
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {s : Finset (Config N)} {f : Amp N} {i j : Fin N}

theorem OnCore.contact_nn (hf : OnCore s f) :
    0 ≤ contact f := by
  have hh (i j : Fin N) : HasSum (fun p ↦ if i = j then 0 else corr f f (transfer i j p))
      (if i = j then 0 else pairMatrix s (fun _ ↦ 1) i j f f) := by
    by_cases hij : i = j
    · simp [hij]
    · simpa only [ite_eq_right hij,one_mul] using pair_matrix_sum hf hf hij (fun _ ↦ 1)
  unfold contact
  unfold pairs
  rw [(hasSum_sum (s := univ) (fun i _ ↦ hasSum_sum (s := univ) (fun j _ ↦ hh i j))).tsum_eq]
  refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
  split
  · exact le_rfl
  simpa only [pairMatrix,one_mul] using equal_fibers_nonneg s (spectator i j) f

theorem Regular.contact_limit (hℓ : 0 < ℓ) (hf : Regular ℓ f) :
    Tendsto (fun n ↦ contact (testCut ℓ n f)) atTop (𝓝 (contact f)) := by
  unfold contact
  refine tendsto_tsum_of_dominated_convergence (hf.abs.pairs_sum hf.abs hℓ) ?_
    (Eventually.of_forall fun n p ↦ ?_)
  · intro p
    unfold pairs
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    simpa only [ite_eq_right hij] using core_corr hf.domain hf.domain (transfer i j p)
  · rw [Real.norm_eq_abs]
    unfold pairs
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_))
    split_ifs
    · simp
    exact core_corr_bound hℓ hf.domain hf.domain n _

theorem Regular.contact_nonneg (hℓ : 0 < ℓ) (hf : Regular ℓ f) :
    0 ≤ contact f := ge_of_tendsto (hf.contact_limit hℓ)
      (Eventually.of_forall fun n ↦ (testCut_core hℓ f n).contact_nn)

theorem component_sq (ℓ : ℝ) (x : Config N) (a : Axis N) :
    component ℓ x a ^ 2 ≤ free ℓ x := by
  rw [free_components]
  exact single_le_sum (f := fun i ↦ component ℓ x i ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ _)

theorem Regular.momentum (h : Regular ℓ f) (a : Axis N) :
    Domain ℓ (CoulombBEC.momentum ℓ a f) := by
  constructor
  · apply h.domain.2.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    intro x
    rw [CoulombBEC.momentum,mul_pow]
    exact mul_le_mul_of_nonneg_right (component_sq ℓ x a) (sq_nonneg _)
  · apply h.lap.of_nonneg_of_le (fun x ↦ mul_nonneg (free_nonneg ℓ x) (sq_nonneg _))
    intro x
    rw [CoulombBEC.momentum,mul_pow,CoulombBEC.lap,mul_pow,←mul_assoc,sq (free _ _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (component_sq ℓ x a)
      (free_nonneg _ _)) (sq_nonneg _)

theorem transfer_cost (ℓ : ℝ) (hij : i ≠ j) (p : Wave) :
    free ℓ (transfer i j p) = 2 * energy ℓ p := by
  rw [free]
  have h (k : Fin N) : energy ℓ (transfer i j p k) =
      (if k = i then energy ℓ p else 0) + (if k = j then energy ℓ p else 0) := by
    by_cases hi : k = i
    · subst k; simp [hij]
    by_cases hj : k = j
    · subst k; simp [hij, Ne.symm hij]
    simp [hi,hj,transfer]
  simp [h,sum_add_distrib,two_mul]

end CoulombBEC
