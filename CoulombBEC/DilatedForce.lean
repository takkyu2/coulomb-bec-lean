module

public import CoulombBEC.DilatedValues

/-!
# Long-range force and diagonal Hessian energy at a moving cutoff
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

open MeasureTheory
variable {F : FieldFn b.N}

theorem far_force (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hr : 1 ≤ r) (hR : 0 < R) :
    IntBudget (positionLaw F) (vectorPower (farForce b (R/r))) (b.N * (3 * price b.density R r)) := by
  have hh := IntBudget.repeated (s:=univ) fun a _ ↦ site_sample h hl hd hr hF
    ((far_rapid b.side_pos (div_pos hR (zero_lt_one.trans_le hr))).diff a).sum (grad_decay b.side_pos hR hr a)
  have he : vectorPower (farForce b (R/r)) = fun X ↦ ∑ a, ∑ i,
      ‖siteField b (diffSymbol b.side a (farSymbol b.side (R/r))) i X‖^2 := by
    funext X
    rw [vectorPower,Fintype.sum_prod_type,sum_comm]
    simp only [far_sample]
  rw [he]
  exact hh.weaken (le_of_eq (by simp; ring))

theorem far_diagonal (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hr : 1 ≤ r) (hR : 0 < R) :
    IntBudget (positionLaw F) (diagonalPower b (R/r)) (b.N * (9 * price b.density R r)) := by
  have hh := IntBudget.repeated (s:=univ) fun a _ ↦ IntBudget.repeated (s:=univ) fun c _ ↦
    site_sample h hl hd hr hF (((far_rapid b.side_pos (div_pos hR (zero_lt_one.trans_le hr))).diff c).diff a).sum
      (second_decay b.side_pos hR hr a c)
  have he : diagonalPower b (R/r) = fun X ↦ ∑ a : Three, ∑ c : Three, ∑ i,
      ‖farDiagonal b (R/r) (i,a) c X‖^2 := by
    funext X
    rw [diagonalPower,Fintype.sum_prod_type,sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  rw [he]
  exact hh.weaken (le_of_eq (by simp; ring))

end Zoom

end CoulombBEC
