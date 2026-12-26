module

public import CoulombBEC.GridEvolution

/-!
# Exponential moments with different fields on every step
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [Fintype A] {n : ℕ}

def edgeTwist (U : A → ℝ) (p : A → A → ℝ) (x y : A) :=
  exp (U x - U y) * p x y

def pathDiff (U : Fin n → A → ℝ) (y : Fin (n+1) → A) :=
  ∑ i, (U i (y i.succ) - U i (y i.castSucc))

omit [Fintype A] in
theorem pathProd_twist (K : Fin n → A → A → ℝ) (U : Fin n → A → ℝ)
    (y : Fin (n+1) → A) :
    pathProd (fun i ↦ edgeTwist (U i) (K i)) y =
      exp (pathDiff U y) * pathProd K y := by
  simp only [pathProd,edgeTwist,prod_mul_distrib,pathDiff,exp_sum]

theorem bridge_exponent {p : A → A → ℝ} {W : A → ℝ}
    (f g : A → ℝ) (U : Fin (n+1) → A → ℝ) (d : Fin n → ℝ) (a : ℝ)
    (h : ∀ i : Fin n, MatrixCap (edgeTwist (U i.castSucc) (interiorLink p W)) (exp (d i)))
    (he : MatrixCap (edgeTwist (U (Fin.last n)) p) (exp a)) :
    (𝔼 y, bridgeChain p W f g y * exp (pathDiff U y)) ≤
      exp ((∑ i, d i)+a) * rms f * rms g := by
  let K := fun i ↦ edgeTwist (U i) (bridgeLink p W n i)
  let D : Fin (n+1) → ℝ := Fin.snoc d a
  have hc (i) : MatrixCap (K i) (exp (D i)) := by
    induction i using Fin.lastCases with
    | last => simp only [K,D,bridgeLink_end,Fin.snoc_last]; exact he
    | cast i => simp only [K,D,bridgeLink_mid,Fin.snoc_castSucc]; exact h i
  have hh := (le_abs_self _).trans (trip_bound K f g D hc)
  have hd : (∑ i, D i) = (∑ i, d i)+a := by simp [Fin.sum_univ_castSucc,D]
  rw [hd] at hh
  refine le_trans (le_of_eq ?_) hh
  unfold trip K
  refine expect_congr rfl fun y _ ↦ ?_
  rw [pathProd_twist,bridgeChain]
  ring

variable {m : ℕ+} {N : ℕ}

theorem grid_free_twist (ℓ s : ℝ) (m : ℕ+) (U : Torus N → ℝ) :
    gridMatrix (twistedHeat ℓ s U) m = edgeTwist (gridWave U m) (gridFree ℓ s m) := by
  funext x y
  simp only [gridMatrix,twistedHeat,edgeTwist,gridWave,gridFree,exp_sub,exp_neg,div_eq_mul_inv,
    Pi.zero_apply,exp_zero,inv_one,one_mul]

theorem grid_step_twist (b : Box) (E s ρ : ℝ) (m : ℕ+) (U : Torus b.N → ℝ) :
    gridMatrix (twistedStep b.side s U (capWeight b E s ρ)) m =
      edgeTwist (gridWave U m) (interiorLink (gridFree b.side s m) (gridWeight b E s ρ m)) := by
  funext x y
  change gridWeight b E s ρ m x * gridMatrix (twistedHeat b.side s U) m x y = _
  rw [grid_free_twist]
  unfold edgeTwist interiorLink
  ring

end CoulombBEC
