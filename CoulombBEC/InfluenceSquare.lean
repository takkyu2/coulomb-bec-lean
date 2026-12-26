module

public import CoulombBEC.ThirdContact

/-!
# A column estimate for coefficients with two lost powers of separation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}
variable {δ : ℝ} {s : Finset (Fin N × Fin N)} {e f : Fin N × Fin N}

namespace FamilyAt
variable (h : FamilyAt ℓ σ δ X s)
include h

theorem sum_attached {u : Fin N → ℝ} (k : Fin N) (hu : ∀ i, 0 ≤ u i) :
    ∑ e ∈ s, (if e.1 = k then 0 else u e.1) ≤ ∑ i ∈ univ.erase k, u i := by
  refine (h.sum_roots (u := fun i ↦ if i = k then 0 else u i) (fun i ↦ by
    split <;> simp [hu])).trans_eq ?_
  rw [← sum_erase_add _ _ (mem_univ k),ite_eq_left rfl,add_zero]
  exact sum_congr rfl fun _ hi ↦ ite_eq_right (mem_erase.mp hi).1

theorem sum_self (k : Fin N) {C : ℝ} (hc : 0 ≤ C) :
    ∑ e ∈ s, (if e.1 = k then C else 0) ≤ C := by
  simpa using h.sum_roots (u := fun i ↦ if i = k then C else 0) (fun i ↦ by
    split <;> simp [hc])

theorem column_speed (k : Fin N) {R : ℝ} (hδ : δ ≤ R) :
    ∑ e ∈ s, influence ℓ X e k / sep ℓ e.1 e.2 X ^ 2 ≤
      2 * incident (ballKernel ℓ R 0) k X + R^2 * incident (fourthTail ℓ R) k X := by
  let u (i : Fin N) := ballKernel ℓ R 0 (relativeSite k i X)
  let v (i : Fin N) := fourthTail ℓ R (relativeSite k i X)
  let C := ∑ i ∈ univ.erase k, u i
  have hn (i) : 0 ≤ u i := ballKernel_nn _ _ _ _
  have hv (i) : 0 ≤ v i := fourthTail_nn _ _ _
  have hc : 0 ≤ C := sum_nonneg fun i _ ↦ hn i
  have hm (e) (he : e ∈ s) : influence ℓ X e k / sep ℓ e.1 e.2 X ^ 2 ≤
      (if e.1 = k then C else 0) + (if e.1 = k then 0 else u e.1) +
        R^2 * (if e.1 = k then 0 else v e.1) := by
    obtain ⟨hi,hr⟩ := h e he
    have hp := hr.trans hδ
    by_cases hh : e.1 = k
    · subst k
      simp only [ite_true,mul_zero,add_zero,influence,reach_root,one_pow,one_div]
      rw [← ball_at hi.pos hp]
      exact single_le_sum (f := u) (fun i _ ↦ hn i) (mem_erase.mpr ⟨hi.ne.symm,mem_univ _⟩)
    simp only [ite_eq_right hh,zero_add]
    by_cases hs : sep ℓ k e.1 X ≤ R
    · have ht := hi.pos.trans_le (hi.nearest (Ne.symm hh))
      rw [sep_swap ℓ k e.1 X] at ht
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sq_nonneg _) (hv _))
      unfold u
      rw [ball_at ht hs,sep_swap ℓ e.1 k X]
      exact (hi.reach_decay (Ne.symm hh)).1
    exact le_add_of_nonneg_of_le (hn _) (hi.influence_far (Ne.symm hh) hp (lt_of_not_ge hs))
  refine (sum_le_sum hm).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,two_mul]
  exact add_le_add (add_le_add (h.sum_self k hc) (h.sum_attached k hn))
    (mul_le_mul_of_nonneg_left (h.sum_attached k hv) (sq_nonneg _))

end FamilyAt

theorem FamilyAt.column_spill (h : FamilyAt ℓ σ δ X s) (k : Fin N) (hδ : δ ≤ ℓ/8) :
    (∑ e ∈ s, if k ∈ spectators e.1 e.2 then influence ℓ X e k / sep ℓ e.1 e.2 X ^ 2 else 0) ≤
      (∑ i ∈ univ.erase k, spill ℓ δ k i X) + δ^2 * incident (fourthTail ℓ δ) k X := by
  let u (i : Fin N) := spill ℓ δ k i X + δ^2 * fourthTail ℓ δ (relativeSite k i X)
  have hn (i) : 0 ≤ u i := add_nonneg (spill_bounds _ _ _ _ _).1
    (mul_nonneg (sq_nonneg _) (fourthTail_nn _ _ _))
  refine le_trans ?_ ((h.sum_attached k hn).trans_eq (by unfold u incident; rw [sum_add_distrib,
    ← mul_sum]))
  refine sum_le_sum fun e he ↦ ?_
  by_cases hk : k ∈ spectators e.1 e.2
  · rw [ite_eq_left hk,ite_eq_right (mem_spectators.mp hk).2.symm]
    exact (h e he).1.influence_spill hk (h e he).2 hδ
  rw [ite_eq_right hk]
  split <;> simp [hn]

end CoulombBEC
