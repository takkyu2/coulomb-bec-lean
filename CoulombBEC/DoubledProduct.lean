module

public import CoulombBEC.RelativeFamily

/-!
# Mixed products indexed by two sets of distinct neighbours
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ι : Type} [DecidableEq ι] {s t : Finset ι}

theorem prod_multiplicity (s t : Finset ι) (f : ι → ℝ) :
    (∏ j ∈ s ∪ t, if j ∈ s ∩ t then (f j)^2 else f j) =
      (∏ j ∈ s, f j) * ∏ j ∈ t, f j := by
  have he (j : ι) : (if j ∈ s ∩ t then (f j)^2 else f j) =
      f j * (if j ∈ s ∩ t then f j else 1) := by split <;> simp [sq]
  simp_rw [he]
  rw [prod_mul_distrib,← prod_filter,show (s ∪ t).filter (· ∈ s ∩ t) = s ∩ t from
    by ext; simp; tauto,prod_union_inter]

theorem prod_occupancy (hst : s.card = t.card) (A B : ℝ) :
    (∏ j ∈ s ∪ t, if j ∈ s ∩ t then B else A) =
      ∏ j ∈ t, if j ∈ s then B else A^2 := by
  have hh : s ∩ t ⊆ s ∪ t := inter_subset_left.trans subset_union_left
  have h₁ := card_union_add_card_inter s t
  have h₂ := card_le_card (inter_subset_right : s ∩ t ⊆ t)
  have h₃ := card_le_card hh
  have he : (s ∪ t).filter (· ∈ s ∩ t) = s ∩ t := by ext; simp; tauto
  have hf : t.filter (· ∈ s) = s ∩ t := by ext; simp [and_comm]
  have hc := card_filter_add_card_filter_not (s := s ∪ t) (· ∈ s ∩ t)
  have hd := card_filter_add_card_filter_not (s := t) (· ∈ s)
  rw [he] at hc
  rw [hf] at hd
  rw [prod_ite,prod_ite,he,hf]
  simp only [prod_const,← pow_mul]
  congr 2
  omega

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {i : Fin b.N} {g : Site → ℝ}

theorem Ground.double_product (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hi : Integrable g volume) (hg : ∀ y, 0 ≤ g y)
    (h2 : Integrable (fun y ↦ g y ^ 2) volume)
    {s t : Finset (Fin b.N)} (hs : i ∉ s) (ht : i ∉ t) (hst : s.card = t.card) :
    let U := fun X ↦ (∏ j ∈ s, g (relativeSite i j X)) * ∏ k ∈ t, g (relativeSite i k X)
    Integrable U (positionLaw F) ∧
    (∫ X, U X ∂positionLaw F) ≤ marginalConstant ((s ∪ t).card+1) *
      ∏ j ∈ t, if j ∈ s then (∫ y, g y^2) else (∫ y, g y)^2 := by
  let f := fun j (y : Site) ↦ if j ∈ s ∩ t then g y^2 else g y
  have hf (j) (_ : j ∈ s ∪ t) : Integrable (f j) volume := by
    by_cases hj : j ∈ s ∩ t <;> simp only [f,hj,ite_true,ite_false] <;> assumption
  have hn (j) (_ : j ∈ s ∪ t) (y) : 0 ≤ f j y := by
    unfold f
    split
    · exact sq_nonneg _
    · exact hg _
  have he (X) : (∏ j ∈ s ∪ t, f j (relativeSite i j X)) =
      (∏ j ∈ s, g (relativeSite i j X)) * ∏ k ∈ t, g (relativeSite i k X) :=
    prod_multiplicity s t (fun j ↦ g (relativeSite i j X))
  have hi' (j) : (∫ y, f j y) =
      if j ∈ s ∩ t then (∫ y, g y^2) else (∫ y, g y) := by
    by_cases hj : j ∈ s ∩ t <;> simp only [f,hj,ite_true,ite_false]
  have hh := h.relative_product hl hd hF (show i ∉ s ∪ t by simp [hs,ht]) f hf hn
  simp only [he,hi',prod_occupancy hst] at hh
  exact hh

end CoulombBEC
