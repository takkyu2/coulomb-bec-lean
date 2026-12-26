module

public import CoulombBEC.SmoothSums
public import CoulombBEC.AbsorberInverse

/-!
# Smooth parameter dependence without differentiating the inverse expansion
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {J : Type} [Fintype J] [DecidableEq J]
    {P : Torus N → J → J → ℝ} {u : Torus N → J → ℝ} {M : Torus N → Matrix J J ℝ}

theorem BoxSmooth.det (hm : ∀ y z, BoxSmooth ℓ (fun X ↦ M X y z)) :
    BoxSmooth ℓ (fun X ↦ (M X).det) := by
  simp only [Matrix.det_apply']
  apply BoxSmooth.finSum
  intro p _
  exact (BoxSmooth.const _ _).mul (BoxSmooth.finProd (fun i _ ↦ hm (p i) i))

theorem BoxSmooth.network (hp : ∀ y z, BoxSmooth ℓ (fun X ↦ P X y z))
    (hu : ∀ y, BoxSmooth ℓ (fun X ↦ u X y)) (y z : J) :
    BoxSmooth ℓ (fun X ↦ networkMatrix (P X) (u X) y z) := by
  simp only [networkMatrix,Matrix.sub_apply,Matrix.diagonal_apply,Matrix.of_apply]
  by_cases hy : y = z
  · simp only [hy,ite_true]
    exact ((BoxSmooth.finSum (s:=univ) (fun k _ ↦ hp z k)).add (hu z)).sub (hp z z)
  · simp only [hy,ite_false]
    exact (BoxSmooth.const _ 0).sub (hp y z)

theorem BoxSmooth.solve (hp : ∀ y z, BoxSmooth ℓ (fun X ↦ P X y z))
    (hu : ∀ y, BoxSmooth ℓ (fun X ↦ u X y)) (hc : ∀ X, Conducting (P X) (u X))
    (f : J → ℝ) (i : J) :
    BoxSmooth ℓ (fun X ↦ potentialSolve (P X) (u X) f i) := by
  let A := fun X ↦ networkMatrix (P X) (u X)
  have ha : ∀ y z, BoxSmooth ℓ (fun X ↦ A X y z) := BoxSmooth.network hp hu
  have hb : ∀ y z, BoxSmooth ℓ (fun X ↦ (A X).updateCol i f y z) := by
    intro y z
    simp only [Matrix.updateCol_apply]
    by_cases hz : z = i
    · simp only [hz,ite_true]
      exact .const _ _
    · simp only [hz,ite_false]
      exact ha y z
  simp only [potentialSolve,Pi.smul_apply,smul_eq_mul,Matrix.cramer_apply]
  exact ((BoxSmooth.det (M:=A) ha).inv (fun X ↦ (hc X).det)).mul
    (BoxSmooth.det (M:=fun X ↦ (A X).updateCol i f) hb)

end CoulombBEC
