module

public import CoulombBEC.RecordCost

/-!
# Bounding the total price of all packed records, and the separate contribution of nonempty ones
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Roof

variable {b : ℕ} {a : ℝ} {J : ZMod b → ℝ} {t : ℕ}

theorem records (V : Finset (Node b)) (a : ℝ) :
    (∑ U ∈ V.powerset, exp (-(a+3) * weight U)) ≤
      exp (∑ x ∈ V, exp (-(a+3) * x.2)) := by
  have hh (U : Finset (Node b)) : exp (-(a+3) * weight U) =
      ∏ x ∈ U, exp (-(a+3) * x.2) := by
    rw [weight,Nat.cast_sum,mul_sum,exp_sum]
  simp_rw [hh]
  rw [← prod_one_add,exp_sum]
  refine prod_le_prod₀ (fun _ _ ↦ add_nonneg zero_le_one (exp_pos _).le) ?_
  exact fun x _ ↦ by rw [add_comm]; exact add_one_le_exp _

variable [NeZero b]

open Classical in
def nonemptyRecords (J : ZMod b → ℝ) (t : ℕ) :=
  ((sites J t).powerset.erase ∅).filter Packed

theorem nonempty_records (ha : 0 ≤ a) (hj : ∀ i, 0 ≤ J i) (t : ℕ) :
    (∑ U ∈ nonemptyRecords J t, exp (-(a+3) * weight U)) ≤
      exp (2 * exp (-a) * ∑ i, J i) - 1 := by
  classical
  have he := (records (sites J t) a).trans (exp_le_exp.mpr (sites_sum ha hj t))
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _))] at he
  simp only [weight,sum_empty,Nat.cast_zero,mul_zero,exp_zero] at he
  rw [le_sub_iff_add_le,add_comm]
  exact le_trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ ↦ (exp_pos _).le))) he

namespace Pair

variable {Ω : Type} (A : Pair b Ω)

def exceptional (J : ZMod b → ℝ) (a : Ω) (i : ZMod b) :=
  0 < A.high a i ∧ 1 ≤ J i * (A.high a i:ℝ)^2

theorem cover_sites (hj : ∀ i, 0 ≤ J i) (x : Ω) :
    ∃ U ⊆ sites J A.t, Packed U ∧ A.noted U x ∧ A.Covers x (A.exceptional J x) U := by
  refine A.covering x _ (fun i hi ↦ ⟨hi.1,fun u hu ht ↦ at_site.mpr ⟨ht,hi.1.trans_le hu,?_⟩⟩)
  exact hi.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hu) _) (hj i))

end Pair
end Roof

end CoulombBEC
