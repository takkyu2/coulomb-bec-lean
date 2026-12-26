module

public import CoulombBEC.CenteredMoves
public import CoulombBEC.TransferMask

/-!
# Exact baseline and normalized short-track correction terms
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

open Turn

def devOne (j : PathGrid b τ) (E : ℝ) (u v : j.Vertex → ℝ) (f : j.Point → ℝ) :=
  j.shortMean⁻¹ • Turn.single u v (mark f (j.labelMean E))

def devTwo (j : PathGrid b τ) (E : ℝ) (u v : j.Vertex → ℝ) (f : j.Point → ℝ) :=
  (j.shortMean^2)⁻¹ • double u v (marks f (j.labelPair E))

variable {R : j.Point → Prop} {u v : j.Vertex → ℝ}

theorem once_move (hv : j.Valid E) (hτ : 0 < τ) (hp : j.shortMean ≠ 0)
    (h : Preserves R (Turn.toll u v)) :
    let f := Turn.restrict R (j.arrival E)
    Turn.restrict R (j.firstMove E u v) =
      j.shortMean • once u v f (j.devOne E u v f) := by
  dsimp only
  rw [firstMove,one_center hv hτ,h.single_eq,single_expand,once,devOne,smul_add,smul_smul,
    mul_inv_cancel₀ hp,one_smul]

theorem twice_move (hv : j.Valid E) (hτ : 0 < τ) (hp : j.shortMean ≠ 0)
    (h : Preserves R (Turn.toll u v)) (hd : ∀ x, u x*v x = 0) :
    let f := Turn.restrict R (j.arrival E)
    Turn.restrict R (j.secondMove E u v) =
      j.shortMean^2 • twice u v f (j.devOne E u v f) (j.devTwo E u v f) := by
  dsimp only
  rw [secondMove,two_center hv hτ,h.twice_eq hd,double_expand hd,twice,devOne,devTwo,
    shift_scale,smul_add,smul_add,smul_smul,smul_smul,smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hp),one_smul]
  have he : j.shortMean ^ 2 * 2 * j.shortMean⁻¹ = 2 * j.shortMean := by field_simp
  rw [he]

end PathGrid

end CoulombBEC
