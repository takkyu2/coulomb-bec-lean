module

public import CoulombBEC.Network

/-!
# Solving the finite Dirichlet system by Cramer's rule
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {J : Type} [Fintype J] {P : J → J → ℝ} {u f v g : J → ℝ}
open Matrix
variable [DecidableEq J]

def networkMatrix (P : J → J → ℝ) (u : J → ℝ) : Matrix J J ℝ :=
  diagonal (fun y ↦ (∑ z, P y z) + u y) - Matrix.of P

theorem networkMatrix_apply (P : J → J → ℝ) (u v : J → ℝ) :
    networkMatrix P u *ᵥ v = absorber P u v := by
  funext y
  rw [networkMatrix,sub_mulVec,Pi.sub_apply,mulVec_diagonal]
  simp only [absorber,networkL,mul_sub,sum_sub_distrib,mulVec,dotProduct,of_apply,
    sum_mul,add_mul]
  ring

theorem Conducting.det (h : Conducting P u) : (networkMatrix P u).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro f g he
  rw [networkMatrix_apply,networkMatrix_apply] at he
  exact h.injective he

def potentialSolve (P : J → J → ℝ) (u f : J → ℝ) :=
  (networkMatrix P u).det⁻¹ • (networkMatrix P u).cramer f

theorem Conducting.solve (h : Conducting P u) (f : J → ℝ) :
    absorber P u (potentialSolve P u f) = f := by
  rw [← networkMatrix_apply,potentialSolve,Matrix.mulVec_smul,Matrix.mulVec_cramer,
    smul_smul,inv_mul_cancel₀ h.det,one_smul]

theorem Conducting.strict (h : Conducting P u)
    (hf : ∀ y, 0 ≤ f y) (hfu : ∀ y, f y ≤ u y)
    (hp : ∃ y, 0 < f y) (hu : ∃ y, f y < u y) (y : J) :
    0 < potentialSolve P u f y ∧ potentialSolve P u f y < 1 := by
  refine ⟨h.positive_of_image (by rw [h.solve]; exact hf) (by rw [h.solve]; exact hp) y,?_⟩
  have hv : absorber P u (1 - potentialSolve P u f) = u - f := by
    rw [absorber_complement,h.solve]
  refine sub_pos.mp (h.positive_of_image (f:=1-potentialSolve P u f) ?_ ?_ y)
  · rw [hv]
    exact fun i ↦ sub_nonneg.mpr (hfu i)
  · rw [hv]
    obtain ⟨i,hi⟩ := hu
    exact ⟨i,sub_pos.mpr hi⟩

end CoulombBEC
