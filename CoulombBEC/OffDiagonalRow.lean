module

public import CoulombBEC.DoubledProduct

/-!
# Second-moment bookkeeping for distinct neighbours
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {A B : ℝ}

def offSquare (s : Finset ι) (f : ι → ℝ) :=
  ∑ x ∈ s.offDiag, f x.1 * f x.2

omit [DecidableEq ι] in
theorem off_le_sq {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    offSquare s f ≤ (∑ i ∈ s, f i)^2 := by
  have h : s.offDiag ⊆ s ×ˢ s := by
    intro i hi
    exact mem_product.mpr ⟨(mem_offDiag.mp hi).1,(mem_offDiag.mp hi).2.1⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (f := fun x ↦ f x.1*f x.2)
    h (fun _ _ _ ↦ mul_nonneg (hf _) (hf _))) ?_
  rw [sum_product,sq,sum_mul]
  simp only [mul_sum,le_refl]

theorem off_eq_sq (s : Finset ι) (f : ι → ℝ) :
    offSquare s f + ∑ i ∈ s, f i^2 = (∑ i ∈ s, f i)^2 := by
  have he : s.offDiag ∪ s.diag = s ×ˢ s := by
    ext ⟨a,b⟩
    by_cases h : a = b <;> simp [h]
  have hd : Disjoint s.offDiag s.diag := disjoint_left.mpr fun i h h' ↦
    (mem_offDiag.mp h).2.2 (mem_diag.mp h').2
  have hh := sum_union (f := fun x ↦ f x.1 * f x.2) hd
  rw [he,sum_product,sum_comm] at hh
  unfold offSquare
  simpa [sum_diag,sq,sum_mul,mul_sum] using hh.symm

def rowWeight (s : Finset ι) (A B : ℝ) (j : ι) := if j ∈ s then B else A^2

theorem off_row {t : Finset ι} (ht : t.card = 2) (hb : 0 ≤ B) (A : ℝ) (s : Finset ι) :
    offSquare s (rowWeight t A B) ≤ (2*B + s.card * A^2)^2 := by
  have hn (k : ι) : 0 ≤ rowWeight t A B k := by unfold rowWeight;split <;> positivity
  have hh (k : ι) : rowWeight t A B k ≤ (if k ∈ t then B else 0) + A^2 := by
    unfold rowWeight
    split <;> simp [sq_nonneg]
  have he := sum_le_sum (s := s) fun k _ ↦ hh k
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at he
  have hc : (s.filter (· ∈ t)).card ≤ t.card := card_le_card fun _ h ↦ (mem_filter.mp h).2
  rw [ht] at hc
  have hc' : ((s.filter (· ∈ t)).card:ℝ) ≤ 2 := by exact_mod_cast hc
  apply (off_le_sq hn).trans
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ hn _)
    (he.trans (add_le_add (mul_le_mul_of_nonneg_right hc' hb) le_rfl)) _

def fiveMarginal := ∑ n ∈ range 6, marginalConstant n

theorem fiveMarginal_nn : 0 ≤ fiveMarginal := sum_nonneg fun _ _ ↦ marginalConstant_nn _

theorem fiveMarginal_bound {n : ℕ} (hn : n ≤ 5) : marginalConstant n ≤ fiveMarginal :=
  single_le_sum (f := marginalConstant) (fun _ _ ↦ marginalConstant_nn _)
    (mem_range.mpr (by omega : n < 6))

end CoulombBEC
