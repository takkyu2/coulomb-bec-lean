module

public import CoulombBEC.FiniteWalk

/-!
# A finite heat convolution on a selected subset of increments
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [DecidableEq I] [Fintype I] [AddCommGroup A] [Fintype A] [DecidableEq A]

omit [AddCommGroup A] [Fintype I] [Fintype A] [DecidableEq A] in
theorem unchanged_prod {s : Finset I} {i : I} (hi : i ∉ s) (p : A → ℝ) (x : I → A) (a : A) :
    (∏ j ∈ s, p (Function.update x i a j)) = ∏ j ∈ s, p (x j) := by
  exact prod_congr rfl fun _ hj ↦ congrArg p
    (Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _)

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem unchanged_sum {s : Finset I} {i : I} (hi : i ∉ s) (x : I → A) (a : A) :
    (∑ j ∈ s, Function.update x i a j) = ∑ j ∈ s, x j :=
  sum_congr rfl fun _ hj ↦ Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _

theorem subset_walk (p : A → ℝ) (s : Finset I) (G : (I → A) → A → ℝ)
    (h : ∀ i ∈ s, ∀ x a, G (Function.update x i a) = G x) :
    (𝔼 x, (∏ i ∈ s, p (x i)) * G x (∑ i ∈ s, x i)) =
      𝔼 x, 𝔼 z, finiteWalk p s.card z * G x z := by
  induction s using Finset.induction_on generalizing G with
  | empty =>
    simp only [prod_empty,sum_empty,one_mul,card_empty,finiteWalk]
    exact expect_congr rfl fun x _ ↦ (atom_test (G x)).symm
  | @insert i s hi ih =>
    let H := fun x z ↦ 𝔼 a, p a * G x (a+z)
    have hh : ∀ j ∈ s, ∀ x a, H (Function.update x j a) = H x := by
      intro j hj x a
      unfold H
      rw [h j (mem_insert_of_mem hj)]
    rw [card_insert_of_notMem hi]
    simp_rw [walk_step p s.card (G _)]
    rw [← ih H hh,avg_update i]
    refine expect_congr rfl fun x _ ↦ ?_
    unfold H
    rw [mul_expect]
    refine expect_congr rfl fun a _ ↦ ?_
    rw [prod_insert hi,sum_insert hi,h i (mem_insert_self i s),unchanged_sum hi,
      unchanged_prod hi,Function.update_self]
    ring

theorem walk_selected (p : A → ℝ) (s : Finset I) (H : A → ℝ) :
    (𝔼 x : I → A, (∏ i ∈ s, p (x i)) * H (∑ i ∈ s, x i)) =
      𝔼 z, finiteWalk p s.card z * H z := by
  simpa using subset_walk p s (fun _ ↦ H) (by intros; rfl)

theorem walk_both (p : A → ℝ) (s : Finset I) (H : A → A → ℝ) :
    (𝔼 x : I → A, (∏ i, p (x i)) * H (∑ i ∈ s, x i) (∑ i, x i)) =
      𝔼 z, finiteWalk p s.card z *
        𝔼 a, finiteWalk p sᶜ.card a * H z (z+a) := by
  let G := fun (x : I → A) z ↦ (∏ i ∈ sᶜ, p (x i)) * H z (z + ∑ i ∈ sᶜ, x i)
  have hg (i) (hi : i ∈ s) (x : I → A) (a) : G (Function.update x i a) = G x := by
    have hn : i ∉ sᶜ := notMem_compl.mpr hi
    unfold G
    rw [unchanged_sum hn,unchanged_prod hn]
  have ht := subset_walk p s G hg
  simp only [G,← mul_assoc,prod_mul_prod_compl,sum_add_sum_compl] at ht
  rw [ht,Finset.expect_comm]
  refine expect_congr rfl fun z _ ↦ ?_
  simp only [mul_assoc,← mul_expect]
  exact congrArg (finiteWalk p s.card z * ·) (walk_selected p sᶜ (fun a ↦ H z (z+a)))

end CoulombBEC
