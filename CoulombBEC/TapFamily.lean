module

public import CoulombBEC.Tapping

/-!
# Smooth charge allocation depending on all particle positions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {I J : Type} [Fintype I] [Fintype J]
    {P : J → J → ℝ} {f : J → ℝ} {A : Torus N → I → ℝ} {R : Torus N → I → J → ℝ}

structure TapFamily (ℓ : ℝ) (P : J → J → ℝ) (f : J → ℝ)
    (A : Torus N → I → ℝ) (R : Torus N → I → J → ℝ) : Prop where
  rate : ∀ i, BoxSmooth ℓ (fun X ↦ A X i)
  cloud : ∀ i y, BoxSmooth ℓ (fun X ↦ R X i y)
  net : ∀ X, TapNet P f (A X) (R X)

theorem BoxSmooth.sq {v : Torus N → ℝ} (hv : BoxSmooth ℓ v) :
    BoxSmooth ℓ (fun X ↦ v X^2) := by
  simp only [pow_two]
  exact hv.mul hv

namespace TapFamily
variable [DecidableEq J] (n : TapFamily ℓ P f A R)
include n

theorem node (y : J) :
    BoxSmooth ℓ (fun X ↦ nodeValue P f (A X) (R X) y) := by
  apply BoxSmooth.solve (P:=fun X ↦ P-tapMatrix (A X) (R X))
    (u:=fun X ↦ f+intake (A X) (R X)) _ _ (fun X ↦ (n.net X).conducts)
  · intro y z
    refine (BoxSmooth.const ℓ (P y z)).sub ?_
    show BoxSmooth ℓ (fun X ↦ tapMatrix (A X) (R X) y z)
    unfold tapMatrix
    exact BoxSmooth.finSum (fun i _ ↦
      ((n.rate i).mul (n.cloud i y)).sq.mul (n.cloud i z).sq)
  · intro y
    refine (BoxSmooth.const ℓ (f y)).add ?_
    show BoxSmooth ℓ (fun X ↦ intake (A X) (R X) y)
    unfold intake
    exact BoxSmooth.finSum (fun i _ ↦ ((n.rate i).mul (n.cloud i y)).sq)

theorem label (i : I) :
    BoxSmooth ℓ (fun X ↦ tapValue (R X) (nodeValue P f (A X) (R X)) i) := by
  unfold tapValue
  exact BoxSmooth.finSum (fun y _ ↦ (n.cloud i y).sq.mul (n.node y))

theorem amount :
    BoxSmooth ℓ (fun X ↦ placedMass f (nodeValue P f (A X) (R X))) := by
  unfold placedMass
  exact BoxSmooth.finSum (fun y _ ↦
    (BoxSmooth.const ℓ (f y)).mul ((BoxSmooth.const ℓ 1).sub (n.node y)))

end TapFamily

end CoulombBEC
