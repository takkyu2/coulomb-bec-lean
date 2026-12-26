module

public import CoulombBEC.TaggedKinetic
public import CoulombBEC.Superposition

/-!
# The short-heat cost of edges touching at least one measured particle
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {s : Finset (Config N)} {ℓ : ℝ} {f : Amp N} {i j k : Fin N}

def shortEdge (s : Finset (Config N)) (ℓ : ℝ) (f : Amp N) (i j : Fin N) :=
  if i = j then 0 else pairMatrix s (shortHeat ℓ 1) i j f f

theorem edge_nn (hℓ : 0 < ℓ) (i j : Fin N) : 0 ≤ shortEdge s ℓ f i j := by
  unfold shortEdge
  split
  · exact le_rfl
  · exact (shortHeat_bounds hℓ _ _ _ _).1

theorem OnCore.edge_swap (hf : OnCore s f) (ℓ : ℝ) (i j : Fin N) :
    shortEdge s ℓ f i j = shortEdge s ℓ f j i := by
  by_cases h : i = j
  · rw [h]
  simp only [shortEdge,ite_eq_right h,ite_eq_right (Ne.symm h),pair_reverse hf h]

theorem OnCore.edge_move (hf : OnCore s f) (ℓ : ℝ) (i j : Fin N) (u : Config N) :
    shortEdge (s.image (fun x ↦ x - u)) ℓ (move u f) i j = shortEdge s ℓ f i j := by
  unfold shortEdge
  split
  · rfl
  rename_i hij
  apply (pair_matrix_sum (hf.moved u) (hf.moved u) hij _).unique
  simp only [corr_move,sub_self,move_zero]
  exact pair_matrix_sum hf hf hij _

theorem edge_unmeasured (hℓ : 0 < ℓ) (hi : i ≠ k) (hj : j ≠ k)
    (s : Finset (Config N)) (f : Amp N) :
    HasSum (fun c ↦ shortEdge s ℓ (measured ℓ 1 k f c) i j)
      (partitionZ ℓ 1 * shortEdge s ℓ f i j) := by
  by_cases hij : i = j
  · simp [shortEdge,hij]
  simp only [shortEdge,ite_eq_right hij,pairMatrix,mul_sum]
  refine hasSum_sum fun x _ ↦ hasSum_sum fun y _ ↦ ?_
  by_cases he : spectator i j x = spectator i j y
  · have hy := congrFun ((same_spectator _ _ _ _).mp he) k
    simp [transfer,hi.symm,hj.symm] at hy
    simp only [he,↓reduceIte,measured,hy]
    convert (packet_mass hℓ one_pos (x k)).mul_right (shortHeat ℓ 1 (y i - x i) * (f x * f y))
      using 1
    funext c
    ring
  · simp [he]

def touched (s : Finset (Config N)) (ℓ : ℝ) (I : Finset (Fin N)) (f : Amp N) :=
  ∑ i, ∑ j, if i ∈ I ∨ j ∈ I then shortEdge s ℓ f i j else 0

def untouchedBy (s : Finset (Config N)) (ℓ : ℝ) (I : Finset (Fin N)) (k : Fin N) (f : Amp N) :=
  ∑ i, ∑ j, if (i ∈ I ∨ j ∈ I) ∧ i ≠ k ∧ j ≠ k then shortEdge s ℓ f i j else 0

theorem OnCore.touched_move (hf : OnCore s f) (ℓ : ℝ) (I : Finset (Fin N)) (u : Config N) :
    touched (s.image (fun x ↦ x - u)) ℓ I (move u f) = touched s ℓ I f := by
  simp only [touched,hf.edge_move]

theorem touched_sub (hℓ : 0 < ℓ) (I : Finset (Fin N)) (k : Fin N) :
    untouchedBy s ℓ I k f ≤ touched s ℓ I f := by
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  by_cases h : i ∈ I ∨ j ∈ I
  · simp only [h,true_and,↓reduceIte]
    split <;> first | exact le_rfl | exact edge_nn hℓ i j
  · simp [h]

theorem untouched_sum (hℓ : 0 < ℓ) (I : Finset (Fin N)) (k : Fin N) :
    HasSum (fun c ↦ untouchedBy s ℓ I k (measured ℓ 1 k f c))
      (partitionZ ℓ 1 * untouchedBy s ℓ I k f) := by
  simp only [untouchedBy,mul_sum]
  refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
  by_cases h : (i ∈ I ∨ j ∈ I) ∧ i ≠ k ∧ j ≠ k
  · simp only [ite_eq_left h]
    exact edge_unmeasured hℓ h.2.1 h.2.2 s f
  · simp [h]

theorem OnCore.touched_insert (hf : OnCore s f) (ℓ : ℝ) (I : Finset (Fin N)) (k : Fin N) :
    touched s ℓ (insert k I) f = untouchedBy s ℓ I k f + 2 * charge s ℓ k f := by
  let a (i j : Fin N) := if i = k then shortEdge s ℓ f i j else 0
  have ha : (∑ i, ∑ j, a i j) = charge s ℓ k f := by
    rw [sum_eq_single_of_mem k (mem_univ k)]
    · simp [a,shortEdge,charge]
    · intro i _ hi; simp [a,hi]
  have hb : (∑ i, ∑ j, a j i) = charge s ℓ k f := (sum_comm.trans ha)
  rw [two_mul,← ha]
  rw [show (∑ i, ∑ j, a i j) + ∑ i, ∑ j, a i j =
      (∑ i, ∑ j, a i j) + ∑ i, ∑ j, a j i by rw [ha,hb]]
  simp only [touched,untouchedBy,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i = k <;> by_cases hj : j = k
  · simp [a,hi,hj,shortEdge]
  · simp [a,hi,hj]
  · simp [a,hi,hj,hf.edge_swap ℓ i k]
  · simp [a,hi,hj]

theorem charge_le_touched (hℓ : 0 < ℓ) (I : Finset (Fin N)) :
    ∑ i ∈ I, charge s ℓ i f ≤ touched s ℓ I f := by
  unfold touched
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ ↦ ?_))
  · exact sum_le_sum fun i hi ↦ le_of_eq (by simp [hi,charge,shortEdge])
  · refine sum_nonneg fun j _ ↦ ?_
    split <;> first | exact edge_nn hℓ _ _ | exact le_rfl

end CoulombBEC
