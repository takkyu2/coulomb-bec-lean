module

public import CoulombBEC.MovingCloudCost
public import CoulombBEC.MarkedMass

/-!
# Smooth allocation between standing still, smearing nearby and transporting to a source
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {I J : Type} [Fintype I] [Fintype J]
    {P : J → J → ℝ} {f : J → ℝ} {A : Torus N → I → ℝ} {R : Torus N → I → J → ℝ}
variable [DecidableEq J] {L : ℝ}

def nodeAt (P : J → J → ℝ) (f : J → ℝ) (A : Torus N → I → ℝ)
    (R : Torus N → I → J → ℝ) (X : Torus N) :=
  nodeValue P f (A X) (R X)

def labelAt (P : J → J → ℝ) (f : J → ℝ) (A : Torus N → I → ℝ)
    (R : Torus N → I → J → ℝ) (i : I) (X : Torus N) :=
  markRate (A X) (R X) (nodeAt P f A R X) i

def deliverAt (P : J → J → ℝ) (f : J → ℝ) (A : Torus N → I → ℝ)
    (R : Torus N → I → J → ℝ) (X : Torus N) :=
  delivery f (nodeAt P f A R X)

def allocate (P : J → J → ℝ) (f : J → ℝ) (A : Torus N → I → ℝ)
    (R : Torus N → I → J → ℝ) (L : ℝ) (i : I) :=
  moveChoice L (labelAt P f A R i) (fun X ↦ R X i) (deliverAt P f A R)

namespace TapFamily
variable (n : TapFamily ℓ P f A R)
include n

theorem mark (i : I) : BoxSmooth ℓ (labelAt P f A R i) :=
  (n.rate i).mul ((n.label i).sqrt (fun X ↦ ((n.net X).tap_bounds i).1))

theorem mark_sq (i : I) (X : Torus N) :
    labelAt P f A R i X ^ 2 = A X i ^ 2 * tapValue (R X) (nodeAt P f A R X) i := by
  rw [labelAt,markRate,nodeAt,mul_pow,Real.sq_sqrt ((n.net X).tap_bounds i).1.le]

theorem squared (X : Torus N) :
    ∑ i, labelAt P f A R i X ^ 2 = placedMass f (nodeAt P f A R X) := by
  simp only [n.mark_sq]
  exact (n.net X).match_mass

theorem target (y : J) : BoxSmooth ℓ (fun Y ↦ deliverAt P f A R Y y) :=
  delivery_smooth (H:=nodeAt P f A R) n.node (fun Y z ↦ ((n.net Y).strict z).2)
    n.amount (fun Y ↦ (n.net Y).outgoing) y

theorem sent (X : Torus N) : ∑ y, deliverAt P f A R X y^2 = 1 :=
  delivery_mass (n.net X).source (fun y ↦ ((n.net X).strict y).2) (n.net X).outgoing

theorem mark_le (ha : ∀ X i, moveFactor L * A X i ^ 2 ≤ 1/2) (i : I) (X : Torus N) :
    moveFactor L * labelAt P f A R i X ^ 2 ≤ 1/2 := by
  rw [n.mark_sq,← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg (moveFactor_pos _).le (sq_nonneg _))
    ((n.net X).tap_bounds i).2).trans (ha X i)

theorem valid (ha : ∀ X i, moveFactor L * A X i ^ 2 ≤ 1/2) (i : I) :
    SmoothChoice ℓ (allocate P f A R L i) :=
  move_choice (n.mark i) (n.cloud i) n.target (n.mark_le ha i)
    (fun X ↦ (n.net X).mass i) n.sent

end TapFamily

end CoulombBEC
