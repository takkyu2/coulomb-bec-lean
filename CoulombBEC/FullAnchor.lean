module

public import CoulombBEC.AnchorShift

/-!
# A common shift independent of the identity of a travelling label
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

def selfPrice := cloudConstant 0 + offsetSize

theorem selfPrice_pos : 0 < selfPrice := add_pos (cloudConstant_pos _) offsetSize_pos

theorem RatioBand.shift {a b c d : ℝ} (hd : 0 ≤ d) (h : |a-b| ≤ c) :
    RatioBand (exp a*d) (exp b*d) c := by
  have hh := abs_le.mp h
  refine ⟨mul_nonneg (exp_pos _).le hd,?_,?_⟩
  · rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hd
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hd

namespace PathGrid

variable {b : Box} {τ B A M : ℝ} {j : PathGrid b τ}
    {I : Finset (Fin b.N)} {i : Fin b.N} {r : j.Path} {y : j.Point}
    {o a : j.Vertex} {z w : Site}

def fullBill (j : PathGrid b τ) (I : Finset (Fin b.N)) (r : j.Path)
    (y : j.Point) (z : Site) :=
  ∑ k, j.s * ((sourceLayer b Iᶜ (meshConfig (j.mid r k)) z +
    sourceLayer b I (meshConfig y) z) / b.density / 2)

theorem bill_gap (j : PathGrid b τ) (hi : i ∈ I) (r : j.Path) (y : j.Point) (z : Site) :
    j.fullBill I r y z - j.anchorBill I i r y z =
      j.n*j.s * centerKernel b (meshSite (y i) - z) / (2*b.density) := by
  have he : sourceLayer b I (meshConfig y) z =
      sourceLayer b (I.erase i) (meshConfig y) z + centerKernel b (meshSite (y i)-z) :=
    (sum_erase_add I (fun k ↦ centerKernel b (meshSite (y k)-z)) hi).symm
  rw [fullBill,anchorBill,← sum_sub_distrib]
  have hh (k : Fin j.n) :
      j.s * ((sourceLayer b Iᶜ (meshConfig (j.mid r k)) z + sourceLayer b I (meshConfig y) z) /
        b.density / 2) - j.s * j.anchor I i (j.mid r k) y z =
      j.s * centerKernel b (meshSite (y i)-z) / (2*b.density) := by
    rw [he,anchor,sparseBase]
    ring
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem fullBill_error (j : PathGrid b τ) (hi : i ∈ I) (hl : 1 < b.side/2)
    (hτ : 0 < τ) (ht : τ ≤ 1) (r : j.Path) (y : j.Point) (z : Site) :
    |j.fullBill I r y z - j.anchorBill I i r y z| ≤ selfPrice / (2*b.density) := by
  have he : 0 ≤ j.n*j.s := mul_nonneg (Nat.cast_nonneg _) (j.step_pos hτ).le
  have hd := mul_pos zero_lt_two b.density_pos
  rw [j.bill_gap hi,abs_div,abs_of_pos hd,abs_mul,abs_of_nonneg he]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) ((j.inner_duration hτ).trans ht)).trans
      (center_bounds hl _)) hd.le

end PathGrid

end CoulombBEC
