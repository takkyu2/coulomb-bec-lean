module

public import CoulombBEC.SparseStrain

/-!
# Splitting the two endpoint rows from a sum over distinct ordered pairs
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {M : Type*} [AddCommMonoid M]

theorem pairSet_sum (u : Fin N × Fin N → M) :
    ∑ e ∈ pairSet N, u e = ∑ i, ∑ j ∈ univ.erase i, u (i,j) := by
  classical
  rw [pairSet,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_erase_add _ _ (mem_univ i),ite_eq_right (not_not.mpr rfl),add_zero]
  exact sum_congr rfl fun j hj ↦ ite_eq_left (ne_of_mem_erase hj).symm

theorem pairSet_reverse (u : Fin N × Fin N → M) :
    ∑ e ∈ pairSet N, u e.swap = ∑ e ∈ pairSet N, u e := by
  apply sum_bij' (fun e _ ↦ e.swap) (fun e _ ↦ e.swap)
  all_goals simp [pairSet,ne_comm]

theorem pairSet_endpoints (u : Fin N × Fin N → M) (k : Fin N) :
    ∑ e ∈ pairSet N, u e =
      (∑ i ∈ univ.erase k, (u (k,i) + u (i,k))) +
        ∑ e ∈ pairSet N, if k ∈ spectators e.1 e.2 then u e else 0 := by
  have ht (v : Fin N × Fin N → M) :
      ∑ e ∈ pairSet N, (if e.1 = k then v e else 0) =
        ∑ i ∈ univ.erase k, v (k,i) := by
    rw [pairSet_sum,sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hr := pairSet_reverse (fun e : Fin N × Fin N ↦ if e.2 = k then u e else 0)
  have ht' : ∑ e ∈ pairSet N, (if e.1 = k then u e.swap else 0) =
      ∑ i ∈ univ.erase k, u (i,k) := ht (fun e ↦ u e.swap)
  rw [sum_add_distrib,← ht u,← ht']
  simp only [Prod.snd_swap] at hr
  rw [hr,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e he ↦ ?_
  have hn := (mem_filter.mp he).2
  by_cases h : e.1 = k
  · subst k
    simp [hn.symm]
  by_cases g : e.2 = k
  · subst k
    simp [hn]
  simp [h,g,Ne.symm h,Ne.symm g]

end CoulombBEC
