module

public import CoulombBEC.Allocation

/-!
# Variations of the allocated amounts in every direction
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

namespace TapFamily
variable (n : TapFamily ℓ P f A R)
include n

theorem mark_varies (ha : ∀ i, Varies ℓ x X (fun Y ↦ A Y i) (a' i))
    (hr : ∀ i y, Varies ℓ x X (fun Y ↦ R Y i y) (r' i y))
    (hv : ∀ y, Varies ℓ x X (fun Y ↦ nodeAt P f A R Y y) (v y)) (i : I) :
    Varies ℓ x X (labelAt P f A R i)
      (markD (A X) a' (R X) r' (nodeAt P f A R X) v i) :=
  (ha i).times ((Varies.label (H:=nodeAt P f A R) hr hv i).root ((n.net X).tap_bounds i).1)

theorem extra_cost (X : Torus N) (a' : I → ℝ) (r' : I → J → ℝ) :
    ∑ i, labelAt P f A R i X ^ 2 * (∑ y, r' i y ^ 2) ≤
      tapWork (A X) a' (R X) r' (nodeAt P f A R X) := by
  refine sum_le_sum fun i _ ↦ ?_
  rw [n.mark_sq]
  have hp : 0 < tapValue (R X) (nodeAt P f A R X) i := ((n.net X).tap_bounds i).1
  have ht : 0 ≤ tapValue r' (nodeAt P f A R X) i :=
    sum_nonneg fun y _ ↦ mul_nonneg (sq_nonneg _) ((n.net X).strict y).1.le
  linarith only [mul_nonneg (sq_nonneg (a' i)) hp.le,mul_nonneg (sq_nonneg (A X i)) ht]

theorem local_cost (hl : 0 < ℓ) (hp : 0 < B)
    (hb : ∀ i y, R X i y ≠ 0 →
      tapValue (R X) (nodeAt P f A R X) i ≤ B * nodeAt P f A R X y)
    (ha : ∀ i, Varies ℓ x X (fun Y ↦ A Y i) (a' i))
    (hr : ∀ i y, Varies ℓ x X (fun Y ↦ R Y i y) (r' i y))
    (hv : ∀ y, Varies ℓ x X (fun Y ↦ nodeAt P f A R Y y) (v y))
    (hq : ∀ y, Varies ℓ x X (fun Y ↦ deliverAt P f A R Y y) (q y)) :
    let W := tapWork (A X) a' (R X) r' (nodeAt P f A R X)
    (∑ i, markD (A X) a' (R X) r' (nodeAt P f A R X) v i^2) ≤ (4+64*B)*W ∧
      (∑ i, labelAt P f A R i X ^ 2 * (∑ y, q y^2)) ≤ 64*B*W := by
  let H := nodeAt P f A R
  have hd := tap_variation n.net ha hr hv
  obtain ⟨hs,ht⟩ := (n.net X).costs (h:=H X) rfl hp hb hd
  constructor
  · rw [add_mul]
    exact (mark_cost (h:=H X) (r:=R X) (fun y ↦ ((n.net X).strict y).1)
      (fun i ↦ ((n.net X).tap_bounds i).1) (A X) a' r' v).trans (add_le_add le_rfl hs)
  · rw [← sum_mul,n.squared]
    exact (delivery_cost (H:=H) hl (n.net X).source hv (fun Y y ↦ ((n.net Y).strict y).2)
      n.amount (fun Y ↦ (n.net Y).outgoing) hq).trans ht

end TapFamily

def allocationRate (B L : ℝ) :=
  3 * moveFactor L * (4+64*B) + 2*L^2 + 2*(64*B)

theorem TapFamily.coordinate (n : TapFamily ℓ P f A R) (hl : 0 < ℓ) (hp : 0 < B)
    (hb : ∀ i y, R X i y ≠ 0 →
      tapValue (R X) (nodeAt P f A R X) i ≤ B * nodeAt P f A R X y)
    (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2)
    (ha : ∀ i, Varies ℓ x X (fun Y ↦ A Y i) (a' i))
    (hr : ∀ i y, Varies ℓ x X (fun Y ↦ R Y i y) (r' i y)) :
    ∑ i, ∑ j, (axisD ℓ x (allocate P f A R L i j) X)^2 ≤
      allocationRate B L * tapWork (A X) a' (R X) r' (nodeAt P f A R X) := by
  let v := fun y ↦ axisD ℓ x (fun Y ↦ nodeAt P f A R Y y) X
  let q := fun y ↦ axisD ℓ x (fun Y ↦ deliverAt P f A R Y y) X
  have hv : ∀ y, Varies ℓ x X (fun Y ↦ nodeAt P f A R Y y) (v y) :=
    fun y ↦ (n.node y).varies hl _ _
  have hq : ∀ y, Varies ℓ x X (fun Y ↦ deliverAt P f A R Y y) (q y) :=
    fun y ↦ (n.target y).varies hl _ _
  obtain ⟨hd,he⟩ := n.local_cost hl hp hb ha hr hv hq
  have hs := sum_le_sum (s:=univ) fun i _ ↦
    choice_coordinate (R:=fun Y ↦ R Y i) (Q:=deliverAt P f A R)
      (n.mark_varies ha hr hv i) (hr i) hq (n.mark_le ht i X)
      ((n.net X).mass i) (n.sent X)
  simp only [sum_add_distrib,← mul_sum] at hs
  refine hs.trans ?_
  unfold allocationRate
  linarith only [mul_le_mul_of_nonneg_left hd (moveFactor_pos L).le,
    mul_le_mul_of_nonneg_left (n.extra_cost X a' r') (sq_nonneg L),he]

end CoulombBEC
