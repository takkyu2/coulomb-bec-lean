module

public import CoulombBEC.AllocationCoordinate

/-!
# The full selection cost reduced to derivatives of local clouds and label weights
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {I J : Type} [Fintype I] [Fintype J]
    {P : J → J → ℝ} {f : J → ℝ} {A : Torus N → I → ℝ} {R : Torus N → I → J → ℝ}
variable [DecidableEq J] {L B : ℝ} {x : Axis N} {X : Torus N} {a' : I → ℝ}
    {r' : I → J → ℝ} {v q : J → ℝ}

def tapExpense (ℓ : ℝ) (A : Torus N → I → ℝ) (R : Torus N → I → J → ℝ)
    (X : Torus N) (h : J → ℝ) :=
  ∑ i, ((realDir ℓ (fun Y ↦ A Y i) X +
    A X i^2 * ∑ y, realDir ℓ (fun Y ↦ R Y i y) X) * tapValue (R X) h i +
      A X i^2 * ∑ y, realDir ℓ (fun Y ↦ R Y i y) X * h y)

omit [DecidableEq J] in
theorem tapExpense_eq (ℓ : ℝ) (A : Torus N → I → ℝ) (R : Torus N → I → J → ℝ)
    (X : Torus N) (h : J → ℝ) :
    tapExpense ℓ A R X h = ∑ x, tapWork (A X) (fun i ↦ axisD ℓ x (fun Y ↦ A Y i) X)
      (R X) (fun i y ↦ axisD ℓ x (fun Y ↦ R Y i y) X) h := by
  unfold tapExpense tapWork
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum,sum_add_distrib,← mul_sum]
  congr 2
  · simp only [realDir]
    congr 1
    rw [sum_comm]
  · unfold realDir tapValue
    simp only [sum_mul]
    rw [sum_comm]

theorem TapFamily.cost (n : TapFamily ℓ P f A R) (hl : 0 < ℓ) (hp : 0 < B)
    (hb : ∀ i y, R X i y ≠ 0 →
      tapValue (R X) (nodeAt P f A R X) i ≤ B * nodeAt P f A R X y)
    (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2) :
    ∑ i, selectionCost ℓ (allocate P f A R L i) X ≤
      allocationRate B L * tapExpense ℓ A R X (nodeAt P f A R X) := by
  have hh := sum_le_sum (s:=univ) fun x _ ↦ n.coordinate hl hp hb ht
    (fun i ↦ (n.rate i).varies hl x X) (fun i y ↦ (n.cloud i y).varies hl x X)
  rw [tapExpense_eq,mul_sum]
  refine le_trans (le_of_eq ?_) hh
  unfold selectionCost realDir
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_comm

end CoulombBEC
