module

public import CoulombBEC.DriftNoise

/-!
# Exact telescoping by the last two marked times
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I : Type} [LinearOrder I] {A : Type} [Fintype A]

def marked (s : Finset I) (v : I → ℝ) (i : I) :=
  (∏ k ∈ s with k < i, (1+v k)) * v i

theorem marks_nn {v : I → ℝ} (s : Finset I) (hv : ∀ i ∈ s, 0 ≤ v i)
    {i} (hi : i ∈ s) : 0 ≤ marked s v i :=
  mul_nonneg (prod_nonneg fun k hk ↦ add_nonneg zero_le_one (hv k (mem_filter.mp hk).1)) (hv i hi)

theorem prod_marks (s : Finset I) (v : I → ℝ) :
    (∏ i ∈ s, (1+v i)) = 1 + ∑ i ∈ s, marked s v i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert i s hi ih =>
    have hn : i ∉ s := fun h ↦ lt_irrefl i (hi i h)
    have hh : marked (insert i s) v i = (∏ k ∈ s, (1+v k)) * v i := by
      rw [marked,filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem hi]
    have he (j) (hj : j ∈ s) : marked (insert i s) v j = marked s v j := by
      rw [marked,filter_insert,ite_eq_right (hi j hj).not_gt]
      rfl
    rw [prod_insert hn,sum_insert hn,hh,sum_congr rfl he,ih]
    ring

theorem mark_pairs (s : Finset I) (v : I → ℝ) :
    (∑ i ∈ s, marked s v i) = ∑ i ∈ s, v i +
      ∑ j ∈ s, ∑ i ∈ s with j < i, marked s v j * v i := by
  have hh (i : I) : marked s v i = v i + ∑ j ∈ s with j < i, marked s v j * v i := by
    rw [marked,prod_marks,add_mul,one_mul,sum_mul]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := (mem_filter.mp hj).2
    have he : ({k ∈ s | k < i}.filter fun k ↦ k < j) = s.filter fun k ↦ k < j := by
      ext k
      simp only [mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.trans hj'⟩,h.2⟩⟩
    rw [marked,he,marked]
  rw [sum_congr rfl (fun i _ ↦ hh i),sum_add_distrib]
  simp only [sum_filter]
  rw [sum_comm]

end CoulombBEC
