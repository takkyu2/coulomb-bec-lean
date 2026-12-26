module

public import CoulombBEC.BridgeMarginal
public import CoulombBEC.DiscreteVariation
public import CoulombBEC.GridDefect

/-!
# Unnormalized finite path measure and bounds on the two endpoint evolutions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {N n : ℕ} {m : ℕ+} {b : Box} {ℓ E s ρ ε : ℝ} {u : Sites b.N m → ℝ}

def gridWeight (b : Box) (E s ρ : ℝ) (m : ℕ+) (x : Sites b.N m) :=
  capWeight b E s ρ (meshConfig x)

def ensemble (b : Box) (E s ρ : ℝ) (u : Sites b.N m → ℝ)
    (x : Fin (n+2) → Sites b.N m) :=
  bridgeChain (gridFree b.side s m) (gridWeight b E s ρ m) u u x

theorem grid_free_symmetric (hl : 0 < ℓ) (hs : 0 < s) (x y : Sites N m) :
    gridFree ℓ s m x y = gridFree ℓ s m y x := by
  simp only [gridFree,gridMatrix,twistedHeat,Pi.zero_apply]
  rw [← jointHeat_even hl hs (meshConfig x - meshConfig y),neg_sub]

theorem grid_free_formula (ℓ s : ℝ) (x y : Sites N m) :
    gridFree ℓ s m x y = ∏ i, siteHeat ℓ s (meshSite (x i - y i)) := by
  simp only [gridFree,gridMatrix,twistedHeat,Pi.zero_apply,neg_zero,exp_zero,one_mul,jointHeat,map_sub]
  rfl

theorem grid_free_pos (hl : 0 < ℓ) (hs : 0 < s) (x y : Sites N m) :
    0 < gridFree ℓ s m x y := by
  rw [grid_free_formula]
  exact prod_pos fun _ _ ↦ siteHeat_pos hl hs _

theorem grid_step_eq (b : Box) (E s ρ : ℝ) (m : ℕ+) :
    gridStep b E s ρ m = interiorLink (gridFree b.side s m) (gridWeight b E s ρ m) := rfl

theorem GroundMesh.march_bound (h : GroundMesh b E s ρ m u ε) (hs : 0 ≤ s) (he : 0 ≤ ε)
    (hn : n*s ≤ 1) : rms (march (gridFree b.side s m) (gridWeight b E s ρ m) u n - u)
      ≤ 3*ε := by
  have hu := rms_defect h.2.2.1 hs he h.2.2.2.2.1 n
  have hx : exp (n*s) ≤ 3 := (exp_le_exp.mpr hn).trans (by linarith [exp_one_lt_d9])
  exact hu.trans (mul_le_mul hx (mul_le_of_le_one_left he hn) (by positivity) (by norm_num))

theorem GroundMesh.landing_bound (h : GroundMesh b E s ρ m u ε) (hs : 0 ≤ s) (he : 0 ≤ ε)
    (hn : n*s ≤ 1) : rms (landing (gridFree b.side s m) (gridWeight b E s ρ m) u n - u)
      ≤ 10*ε := by
  have hd := h.march_bound hs he hn
  have ht := h.2.2.2.2.2
  unfold landing
  refine (rms_triangle _ (matAvg (gridFree b.side s m) u) _).trans
    ((add_le_add ((h.2.2.2.1.diff _ u).trans
      (mul_le_mul_of_nonneg_left hd (exp_pos _).le)) ht).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) he]

end CoulombBEC
