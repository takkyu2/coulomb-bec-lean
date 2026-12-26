module

public import CoulombBEC.FreshSteps
public import CoulombBEC.HeatSlice

/-!
# A conditional test depending on a fresh segment of independent increments
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {T : ℕ} {p G : A → ℝ} {H : (Fin T → A) → ℝ} {r t : Finset (Fin T)} {c : ℝ}

def AtSteps (r : Finset (Fin T)) (H : (Fin T → A) → ℝ) := OffSteps rᶜ H

omit [AddCommGroup A] [DecidableEq A] in
theorem stepAvg_const (p : A → ℝ) (T : ℕ) :
    stepAvg p (fun _ : Fin T → A ↦ 1) = (𝔼 a, p a)^T := by
  have h := avg_independent_prod (fun _ : Fin T ↦ p)
  simpa only [stepAvg,mul_one,prod_const,card_univ,Fintype.card_fin] using h

omit [AddCommGroup A] [DecidableEq A] in
theorem stepAvg_nn (hp : ∀ a, 0 ≤ p a) (hh : ∀ x, 0 ≤ H x) : 0 ≤ stepAvg p H :=
  Finset.expect_nonneg fun x _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ hp _) (hh x)

def Pays (p G : A → ℝ) (n : ℕ) (c : ℝ) :=
  ∀ x : A, (𝔼 z, finiteWalk p n z * G (x+z)) ≤ (𝔼 a, p a)^n * c

theorem step_segment (hp : ∀ a, 0 ≤ p a) (hr : r ⊆ t) (hh : AtSteps r H)
    (hn : ∀ x, 0 ≤ H x) (hg : Pays p G (t.card-r.card) c) :
    stepAvg p (fun x ↦ H x * G (∑ i ∈ t, x i)) ≤ stepAvg p H * c := by
  let f := fun (x : Fin T → A) y ↦ G ((∑ i ∈ r, x i) + y)
  have hp' : OffSteps (t \ r) H := by
    intro i hi
    exact hh i (mem_compl.mpr (mem_sdiff.mp hi).2)
  have hf (i) (hi : i ∈ t \ r) (x : Fin T → A) (a) : f (Function.update x i a) = f x := by
    unfold f
    rw [unchanged_sum (mem_sdiff.mp hi).2]
  have hg' (x) : (𝔼 z, finiteWalk p (t \ r).card z * f x z) ≤ (𝔼 a, p a)^(t \ r).card * c := by
    rw [card_sdiff_of_subset hr]
    exact hg _
  have h := refresh_bound hp hp' hn hf hg'
  have he (x : Fin T → A) : f x (∑ i ∈ t \ r, x i) = G (∑ i ∈ t, x i) := by
    unfold f
    rw [add_comm,sum_sdiff hr]
  simp_rw [he] at h
  exact h

end CoulombBEC
