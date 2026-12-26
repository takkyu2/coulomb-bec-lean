module

public import CoulombBEC.TransverseResidual

/-!
# A fixed-box ceiling used only while refining the auxiliary time and space meshes
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

open Roof

variable {n m : ℕ} [NeZero n] {g : Gate} {b : Box} {τ : ℝ} {j : PathGrid b τ}
  (C : Corridor g b n m)

def limitLoad (g : Gate) (b : Box) (τ : ℝ) (_ : Site) := g.pathRate τ * (1+probeLimit b g.t)

theorem limit_fixed (hg : g.Calibrated b τ n) (p : j.Path) (U : Finset (Node n))
    (z : Pair.Code U) (A : Finset (Fin m)) :
    C.fixed U z (j.loadAt g p) A ≤ C.fixed U z (limitLoad g b τ) A := by
  have h (v : Site) : j.loadAt g p v ≤ limitLoad g b τ v :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (j.burden_cap hg.time hg.short
      (by linarith only [hg.length]) _ _ _)) (zero_le_one.trans (g.pathRate_ge _))
  have hh (P : Curve b g.tube m) (S : Finset (Fin m)) :
      P.tally (j.loadAt g p) S ≤ P.tally (limitLoad g b τ) S :=
    add_le_add (add_le_add (h _) (h _)) (sum_le_sum fun _ _ ↦ h _)
  exact add_le_add (add_le_add (hh _ _) (hh _ _)) (add_le_add (hh _ _) (hh _ _))

variable [NeZero m]

def markLimit (τ : ℝ) (U : Finset (Node n)) (z : Pair.Code U) :=
  let M := C.fixed U z (limitLoad g b τ) univ
  exp (g.costRate/b.density*(C.scale U + M) + 10*M)

theorem mark_le (hg : g.Calibrated b τ n) (p : j.Path) (same : Prop)
    (U : Finset (Node n)) (z : Pair.Code U) (H : Finset (Fin m)) :
    C.residue same U z H p ≤ C.markLimit τ U z := by
  have hx (v) := (PathGrid.loadAt_pos hg.time g p v).le
  have he (A : Finset (Fin m)) :
      C.fixed U z (j.loadAt g p) A ≤ C.fixed U z (limitLoad g b τ) univ :=
    (C.fixed_mono U z hx (subset_univ _)).trans (C.limit_fixed hg p U z univ)
  apply (C.residue_le hg.time same z H p).trans
  apply exp_le_exp.mpr
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (div_pos g.costRate_pos b.density_pos).le)
      (mul_le_mul_of_nonneg_left (he _) (by norm_num))
  exact (mul_le_of_le_one_left (C.fixed_nn U z hx _) (flag_le _)).trans (he _)

end Corridor

end CoulombBEC
