module

public import CoulombBEC.Rms

/-!
# Finite paths over an arbitrary label space and sequential contraction of edges
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

theorem avg_pair (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← univ_product_univ,expect_product]

theorem avg_cons (f : (Fin (n+1) → A) → ℝ) :
    (𝔼 w, f w) = 𝔼 y : Fin n → A, 𝔼 x : A, f (Fin.cons x y) := by
  let e : A × (Fin n → A) ≃ (Fin (n+1) → A) := Fin.consEquiv (fun _ ↦ A)
  rw [← Fintype.expect_equiv e (fun p ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl),
    avg_pair,Finset.expect_comm]

theorem avg_snoc (f : (Fin (n+1) → A) → ℝ) :
    (𝔼 w, f w) = 𝔼 y : Fin n → A, 𝔼 x : A, f (Fin.snoc y x) := by
  let e : A × (Fin n → A) ≃ (Fin (n+1) → A) := Fin.snocEquiv (fun _ ↦ A)
  rw [← Fintype.expect_equiv e (fun p ↦ f (Fin.snoc p.2 p.1)) f (fun _ ↦ rfl),
    avg_pair,Finset.expect_comm]

def pathProd (K : Fin n → A → A → ℝ) (y : Fin (n+1) → A) :=
  ∏ i, K i (y i.succ) (y i.castSucc)

omit [Fintype A] in
theorem pathProd_cons (K : Fin (n+1) → A → A → ℝ) (y : Fin (n+1) → A) (x : A) :
    pathProd K (Fin.cons x y) = K 0 (y 0) x * pathProd (fun i ↦ K i.succ) y := by
  rw [pathProd,Fin.prod_univ_succ,pathProd]
  simp only [Fin.castSucc_zero,Fin.cons_zero,← Fin.succ_castSucc,Fin.cons_succ]

omit [Fintype A] in
theorem pathProd_snoc (K : Fin (n+1) → A → A → ℝ) (y : Fin (n+1) → A) (x : A) :
    pathProd K (Fin.snoc y x) = pathProd (fun i ↦ K i.castSucc) y * K (Fin.last n) x (y (Fin.last n)) := by
  rw [pathProd,Fin.prod_univ_castSucc,pathProd]
  simp only [Fin.succ_last,Fin.snoc_last,Fin.succ_castSucc,Fin.snoc_castSucc]

theorem path_contract (K : Fin (n+1) → A → A → ℝ) (f : A → ℝ) (g : (Fin (n+1) → A) → ℝ) :
    (𝔼 y, f (y 0) * pathProd K y * g (Fin.tail y)) =
      𝔼 y, matAvg (K 0) f (y 0) * pathProd (fun i ↦ K i.succ) y * g y := by
  rw [avg_cons]
  refine expect_congr rfl fun y _ ↦ ?_
  simp only [Fin.cons_zero,pathProd_cons,Fin.tail_cons,matAvg,expect_mul]
  exact expect_congr rfl fun x _ ↦ by ring

end CoulombBEC
