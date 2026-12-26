module

public import CoulombBEC.PhysicalPairSum

/-!
# A lower bound on smooth labelled trials for the unsmoothed point potential
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {F G : FieldFn N} {b : Box} {U : Site → ℝ}
variable {W : Torus N → ℝ} {A : FieldFn b.N}

def TestFloor (ℓ E : ℝ) (W : Torus N → ℝ) :=
  Integrable W volume ∧ ∀ F : FieldFn N, BoxSmooth ℓ F →
    E * normSq F ≤ (∫ X, dirDensity ℓ F X) + expect F W

theorem SiteKernel.integrable (hu : SiteKernel b U (green b.side)) :
    Integrable (pairPotential b U) volume := by
  apply Integrable.const_mul
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦ ?_
  exact (hu.real_lp.comp_measurePreserving
    (relativeSite_preserving (ne_of_mem_erase hj).symm)).integrable (by norm_num)

theorem SiteKernel.expect (hu : SiteKernel b U (green b.side)) (hf : BoxSmooth b.side A) :
    CoulombBEC.expect A (pairPotential b U) = positionPotential b.side A := by
  have hc := hf.cont b.side_pos
  have ht (i : Fin b.N) (j) (hj : j ∈ univ.erase i) :=
    hu.pair_integrable (ne_of_mem_erase hj).symm hc
  have hs := hasSum_sum (s:=univ) fun i _ ↦ hasSum_sum (s:=univ.erase i) fun j hj ↦
    hu.pair_eval (ne_of_mem_erase hj).symm hc
  have hh : CoulombBEC.expect A (pairPotential b U) = (4*b.density)⁻¹ *
      ∑ i, ∑ j ∈ univ.erase i, ∫ X, U (relativeSite i j X) * ‖A X‖^2 := by
    simp only [CoulombBEC.expect,pairPotential,mul_assoc,sum_mul]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (ht i))]
    simp_rw [fun i ↦ integral_finsetSum _ (ht i)]
  rw [hh]
  refine (hs.mul_left _).unique
    (((hf.form_domain b.side_pos).potential_sum b.side_pos).congr_fun fun q ↦ ?_)
  have he (i : Fin b.N) : (∑ j : Fin b.N, if i = j then (0:ℝ) else
      (fc (probabilityFn A) (transfer i j q)).re) =
      ∑ j ∈ univ.erase i, (fc (probabilityFn A) (transfer i j q)).re := by
    rw [← sum_erase_add _ _ (mem_univ i),ite_eq_left rfl,add_zero]
    exact sum_congr rfl fun j hj ↦ ite_eq_right (ne_of_mem_erase hj).symm
  simp only [structurePair,he,← mul_sum,Box.density]
  have := b.vol_pos
  have := b.num_pos
  field_simp

theorem Bottom.test_floor (h : Bottom b E) (hu : SiteKernel b U (green b.side)) :
    TestFloor b.side E (pairPotential b U) := by
  refine ⟨hu.integrable,fun F hf ↦ ?_⟩
  rw [hu.expect hf,← hf.kin_eq b.side_pos]
  exact h.position (hf.form_domain b.side_pos)

end CoulombBEC
