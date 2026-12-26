module

public import CoulombBEC.PairCoordinate

/-!
# Physical components of the external wave and the local phase angle
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ r : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def waveCoord (ℓ : ℝ) (p : Wave) (a : Three) := (p a:ℝ) * mesh ℓ

theorem waveCoord_sq (ℓ : ℝ) (p : Wave) :
    ∑ a, waveCoord ℓ p a ^ 2 = energy ℓ p := coord_sum_sq (point (mesh ℓ) p)

theorem waveCoord_le (ℓ : ℝ) (p : Wave) (a : Three) : |waveCoord ℓ p a| ≤ radius ℓ p := by
  apply le_of_sq_le_sq _ (radius_nonneg _ _)
  rw [sq_abs,← show energy ℓ p = radius ℓ p ^ 2 from rfl,← waveCoord_sq]
  exact single_le_sum (f := fun a ↦ waveCoord ℓ p a ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ a)

theorem kick_coord (ℓ : ℝ) (i : Fin N) (p : Wave) (a : Axis N) :
    component ℓ (kick i p) a = if a.1 = i then waveCoord ℓ p a.2 else 0 := by
  rcases a with ⟨j,c⟩
  by_cases h : j = i <;> simp [component,waveCoord,h]

theorem kick_one_sum (ℓ : ℝ) (i : Fin N) (p : Wave) :
    ∑ a, |component ℓ (kick i p) a| ≤ 3 * radius ℓ p := by
  rw [Fintype.sum_prod_type]
  simp only [kick_coord,apply_ite abs,abs_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true]
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun a _ ↦ waveCoord_le ℓ p a)

def pairArgument (ℓ : ℝ) (p : Wave) (i j : Fin N) :=
  ∑ a, waveCoord ℓ p a • pairCoord ℓ i j a

theorem pairArgument_smooth (hl : 0 < ℓ) (p : Wave) (i j : Fin N) :
    BoxSmooth ℓ (pairArgument ℓ p i j) :=
  BoxSmooth.sum fun _ _ ↦ (pairCoord_smooth hl _ _ _).scale _

namespace ScalePoint
variable (x : ScalePoint N)

theorem argument_size (hr : x.r = sep x.side i j x.pos) (hx : x.r < x.side/8)
    (p : Wave) (n : ℕ) :
    x.size n (pairArgument x.side p i j) ≤ 3 * coordinateBudget n * x.r * radius x.side p := by
  have hs (a) (_ : a ∈ univ) := (pairCoord_smooth x.hl i j a).scale (waveCoord x.side p a)
  refine (x.weights_sum hs n).1.trans ?_
  have he (a : Three) (_ : a ∈ univ) :
      x.size n (waveCoord x.side p a • pairCoord x.side i j a) ≤
        radius x.side p * (coordinateBudget n * x.r) := by
    rw [(x.weights_scale (pairCoord_smooth x.hl i j a) _ _).1,Real.norm_eq_abs]
    exact mul_le_mul (waveCoord_le _ _ _) (x.coord_size hr hx a n)
      (x.size_nn _ _) (radius_nonneg _ _)
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem argument_mark (p : Wave) (i j : Fin N) (b : Axis N) (hi : b.1 ≠ i) (hj : b.1 ≠ j)
    (n : ℕ) : x.mark b n (pairArgument x.side p i j) = 0 := by
  have hs (a) (_ : a ∈ univ) := (pairCoord_smooth x.hl i j a).scale (waveCoord x.side p a)
  refine le_antisymm (((x.weights_sum hs n).2 b).trans_eq (sum_eq_zero fun a _ ↦ ?_))
    (x.mark_nn _ _ _)
  rw [(x.weights_scale (pairCoord_smooth x.hl i j a) _ _).2,x.coord_mark i j a b hi hj,mul_zero]

end ScalePoint

end CoulombBEC
