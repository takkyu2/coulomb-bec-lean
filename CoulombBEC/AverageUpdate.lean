module

public import CoulombBEC.PathProduct

/-!
# Uniform summation over product spaces and single coordinate replacement
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

def swapEntry (i : I) (p : (I → A) × A) := (Function.update p.1 i p.2,p.1 i)

omit [Fintype I] [Fintype A] in
theorem swapEntry_inv (i : I) : Function.Involutive (swapEntry (A:=A) i) := by
  rintro ⟨x,a⟩
  simp [swapEntry]

theorem avg_swap (i : I) (G : (I → A) → A → ℝ) :
    (𝔼 x, 𝔼 a, G x a) = 𝔼 x, 𝔼 a, G (Function.update x i a) (x i) := by
  let e := (swapEntry_inv (A:=A) i).toPerm
  have h := Fintype.expect_equiv e (fun p ↦ G (Function.update p.1 i p.2) (p.1 i))
    (fun p ↦ G p.1 p.2) (fun _ ↦ rfl)
  rw [avg_pair,avg_pair] at h
  exact h.symm

theorem avg_update [Nonempty A] (i : I) (G : (I → A) → ℝ) :
    (𝔼 x, G x) = 𝔼 x, 𝔼 a, G (Function.update x i a) := by
  simpa using avg_swap i (fun x (_ : A) ↦ G x)

theorem avg_independent_prod (G : I → A → ℝ) :
    (𝔼 x : I → A, ∏ i, G i (x i)) = ∏ i, 𝔼 a, G i a := by
  simp only [expect_eq_sum_div_card,prod_div_distrib,card_univ,prod_const,
    Fintype.card_fun,Nat.cast_pow,Fintype.prod_sum]

end CoulombBEC
