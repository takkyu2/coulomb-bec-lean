module

public import CoulombBEC.ExternalPotential

/-!
# Identities for ordered pairs and reference positions, including empty subfamilies
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {α : Type} [DecidableEq α]

def doubleLayer (s : Finset α) (V : α → α → ℝ) := ∑ i ∈ s, ∑ k ∈ s.erase i, V i k

theorem doubleLayer_flip (s : Finset α) (V : α → α → ℝ) :
    doubleLayer s (fun i k ↦ V k i) = doubleLayer s V := by
  have he (Z : α → α → ℝ) : doubleLayer s Z =
      ∑ i ∈ s, ∑ k ∈ s, if i = k then 0 else Z i k := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← add_sum_erase _ _ hi,ite_eq_left rfl,zero_add]
    exact sum_congr rfl fun k hk ↦ (ite_eq_right (mem_erase.mp hk).1.symm).symm
  rw [he,he,sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ by
    by_cases hi : i=k
    · simp [hi]
    simp [hi,Ne.symm hi]

theorem doubleLayer_union (V : α → α → ℝ) {s t : Finset α} (hd : Disjoint s t)
    (hv : ∀ i k, V i k = V k i) :
    doubleLayer (s ∪ t) V = doubleLayer s V + doubleLayer t V +
      2 * (∑ i ∈ s, ∑ k ∈ t, V i k) := by
  have part {u v : Finset α} (h : Disjoint u v) :
      (∑ i ∈ u, ∑ k ∈ (u ∪ v).erase i, V i k) =
      doubleLayer u V + ∑ i ∈ u, ∑ k ∈ v, V i k := by
    rw [doubleLayer,← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have hh : (u ∪ v).erase i = u.erase i ∪ v := by
      have hni := Finset.disjoint_left.mp h hi
      ext k
      simp only [mem_union,mem_erase]
      by_cases he : k=i
      · simp [he,hni]
      simp [he]
    rw [hh,sum_union (Disjoint.mono_left (erase_subset _ _) h)]
  have ht := part hd.symm
  rw [union_comm t s] at ht
  have hh : (∑ i ∈ t, ∑ k ∈ s, V i k) = ∑ i ∈ s, ∑ k ∈ t, V i k := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ hv k i
  rw [doubleLayer,sum_union hd,part hd,ht,hh]
  ring

theorem doubleLayer_partition [Fintype α] (V : α → α → ℝ) (s : Finset α)
    (hv : ∀ i k, V i k = V k i) :
    doubleLayer univ V = doubleLayer s V + doubleLayer sᶜ V +
      2 * (∑ i ∈ s, ∑ k ∈ sᶜ, V i k) := by
  simpa using doubleLayer_union V (disjoint_compl_right (a:=s)) hv

theorem doubleLayer_residual (s : Finset α) (V U W : α → α → ℝ) :
    doubleLayer s (fun i k ↦ V i k - U i k - U k i + W i k) =
      doubleLayer s V - 2 * doubleLayer s U + doubleLayer s W := by
  have he := doubleLayer_flip s U
  simp only [doubleLayer,sum_add_distrib,sum_sub_distrib] at he ⊢
  rw [he]
  ring

end CoulombBEC
