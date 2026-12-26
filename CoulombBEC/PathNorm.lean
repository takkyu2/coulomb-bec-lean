module

public import CoulombBEC.PathProduct

/-!
# Matrix norm bounds for simultaneous tests at arbitrary edge sets
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [Fintype A] {n : ℕ}

def trip (K : Fin n → A → A → ℝ) (f g : A → ℝ) :=
  𝔼 x, f (x 0) * pathProd K x * g (x (Fin.last n))

theorem trip_nil (K : Fin 0 → A → A → ℝ) (f g : A → ℝ) :
    trip K f g = 𝔼 x, f x * g x := by
  rw [trip,avg_cons]
  simp [pathProd,Fin.last_zero,Finset.expect_const]

theorem trip_cons (K : Fin (n+1) → A → A → ℝ) (f g : A → ℝ) :
    trip K f g = trip (fun i : Fin n ↦ K i.succ) (matAvg (K 0) f) g :=
  path_contract K f (fun y ↦ g (y (Fin.last n)))

theorem trip_bound (K : Fin n → A → A → ℝ) (f g : A → ℝ) (d : Fin n → ℝ)
    (h : ∀ i, MatrixCap (K i) (exp (d i))) :
    |trip K f g| ≤ exp (∑ i, d i) * rms f * rms g := by
  induction n generalizing f with
  | zero => simpa [trip_nil] using rms_cs f g
  | succ n ih =>
    rw [trip_cons,Fin.sum_univ_succ,exp_add]
    refine (ih (fun i ↦ K i.succ) _ (fun i ↦ d i.succ) (fun i ↦ h i.succ)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (rms_nn g)
    rw [mul_comm (exp (d 0)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (h 0 f) (exp_pos _).le

end CoulombBEC
