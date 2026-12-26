module

public import CoulombBEC.CappedGreen
public import CoulombBEC.SmoothLower

/-!
# A uniform barrier near a coincidence for each fixed box
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {ρ : ℝ} {X : Torus b.N}

theorem cappedEnergy_match (hx : Clearance b.side (ρ/2) X) :
    cappedEnergy b ρ X = pointEnergy b X := by
  unfold cappedEnergy pointEnergy pairPotential
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ cappedGreen_match ?_
  have hh := hx i j (ne_of_mem_erase hj).symm
  rw [show 2*(ρ/2) = ρ by ring] at hh
  exact hh.le

theorem cappedEnergy_le (ρ : ℝ) (hx : Clearance b.side 0 X) :
    cappedEnergy b ρ X ≤ pointEnergy b X := by
  unfold cappedEnergy pointEnergy pairPotential
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦
    cappedGreen_le ρ ?_) (by have := b.density_pos; positivity)
  have hh := hx i j (ne_of_mem_erase hj).symm
  rwa [mul_zero] at hh

def capBase (b : Box) := neutralFactor b * (1 + regularGreenCost 1)

theorem cap_base (hl : 1 < b.side/2) (ρ : ℝ) (X : Torus b.N) :
    pairPotential b (cappedCore b.side ρ) X - capBase b ≤ cappedEnergy b ρ X := by
  unfold capBase cappedEnergy
  rw [← pair_constant b _ X]
  simp only [pairPotential,← mul_sub,← sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
    cappedGreen_floor hl ρ _) (by have := b.density_pos; positivity)

theorem cap_floor (hl : 1 < b.side/2) (ρ : ℝ) (X : Torus b.N) :
    -capBase b ≤ cappedEnergy b ρ X := by
  have hh : 0 ≤ pairPotential b (cappedCore b.side ρ) X :=
    mul_nonneg (by have := b.density_pos; positivity)
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ cappedCore_nn b.side_pos _ _)
  linarith only [cap_base hl ρ X,hh]

theorem cap_barrier (hl : 1 < b.side/2) (hr : ρ ≤ 1/2)
    (hx : ¬ Clearance b.side (ρ/2) X) :
    (4*b.density)⁻¹ * (1/ρ/(4*π)) - capBase b ≤ cappedEnergy b ρ X := by
  unfold Clearance at hx
  push Not at hx
  obtain ⟨i,j,hij,hj⟩ := hx
  rw [show 2*(ρ/2) = ρ by ring] at hj
  change siteRadius b.side (relativeSite i j X) ≤ ρ at hj
  refine le_trans (sub_le_sub ?_ le_rfl) (cap_base hl ρ X)
  have hm (a c : Fin b.N) : 0 ≤ cappedCore b.side ρ (relativeSite a c X) :=
    cappedCore_nn b.side_pos _ _
  have he : 1/ρ/(4*π) = cappedCore b.side ρ (relativeSite i j X) := by
    rw [cappedCore,max_eq_left hj,cut_one zero_lt_one (radius_nn b.side_pos _) (hj.trans hr)]
  rw [he]
  exact mul_le_mul_of_nonneg_left ((single_le_sum (fun k _ ↦ hm i k)
    (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)).trans
      (single_le_sum (s:=univ) (f:=fun a ↦ ∑ k ∈ univ.erase a,
        cappedCore b.side ρ (relativeSite a k X)) (fun a _ ↦ sum_nonneg fun k _ ↦ hm a k)
        (mem_univ i))) (by have := b.density_pos; positivity)

end CoulombBEC
