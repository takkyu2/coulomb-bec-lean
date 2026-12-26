module

public import CoulombBEC.NetworkNear

/-!
# A local upper bound for all derivatives of the random placement
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {I J : Type} [Fintype I] [Fintype J]
    {P : J → J → ℝ} {f : J → ℝ} {A : Torus N → I → ℝ} {R : Torus N → I → J → ℝ}
variable [DecidableEq J] {B L : ℝ} {X : Torus N} {m : I → ℝ}

def cloudControl (ℓ : ℝ) (P : J → J → ℝ) (f : J → ℝ) (R : Torus N → I → J → ℝ)
    (X : Torus N) (B : ℝ) :=
  ∀ i y, R X i y ≠ 0 → ∀ z,
    nodeScale P f y * ((R X i z)^2 + realDir ℓ (fun Y ↦ R Y i z) X) ≤ B * P y z

theorem realDir_nn (ℓ : ℝ) (v : Torus N → ℝ) (X : Torus N) : 0 ≤ realDir ℓ v X :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

namespace TapFamily
variable (n : TapFamily ℓ P f A R)
include n

theorem price_local (hp : 0 < B) (hc : cloudControl ℓ P f R X B) (i : I) :
    let D := fun z ↦ realDir ℓ (fun Y ↦ R Y i z) X
    (∑ z, D z) ≤ B ∧
    (∑ z, D z * nodeAt P f A R X z) ≤ 2 * B * tapValue (R X) (nodeAt P f A R X) i := by
  let D := fun z ↦ realDir ℓ (fun Y ↦ R Y i z) X
  have he (y) (hy : R X i y ≠ 0) (z) : nodeScale P f y * D z ≤ B * P y z :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
      ((n.net X).scale_pos y).le).trans (hc i y hy z)
  refine ⟨?_,(n.net X).near_in_mean hp i D he⟩
  obtain ⟨y,hy⟩ : ∃ y, R X i y ≠ 0 := by
    by_contra! ht
    have hm := (n.net X).mass i
    simp [ht] at hm
  apply (mul_le_mul_iff_right₀ ((n.net X).scale_pos y)).mp
  have hx := sum_le_sum (s:=univ) fun z _ ↦ he y hy z
  rw [← mul_sum,← mul_sum] at hx
  refine hx.trans ?_
  unfold nodeScale
  linarith only [mul_nonneg hp.le ((n.net X).source y)]

theorem price_cap (hp : 0 < B) (hc : cloudControl ℓ P f R X B)
    (hm : ∀ i, realDir ℓ (fun Y ↦ A Y i) X ≤ m i * A X i^2) :
    tapExpense ℓ A R X (nodeAt P f A R X) ≤
      3 * B * placedMass f (nodeAt P f A R X) + ∑ i, m i * labelAt P f A R i X ^ 2 := by
  rw [← n.squared,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [n.mark_sq]
  obtain ⟨ha,hb⟩ := n.price_local hp hc i
  have hn : 0 < tapValue (R X) (nodeAt P f A R X) i := ((n.net X).tap_bounds i).1
  have hs := sq_nonneg (A X i)
  linarith only [mul_le_mul_of_nonneg_right (hm i) hn.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hs) hn.le,
    mul_le_mul_of_nonneg_left hb hs]

theorem local_selection (hl : 0 < ℓ) (hp : 0 < B) (hc : cloudControl ℓ P f R X B)
    (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2)
    (hm : ∀ i, realDir ℓ (fun Y ↦ A Y i) X ≤ m i * A X i^2) :
    ∑ i, selectionCost ℓ (allocate P f A R L i) X ≤ allocationRate (2*B) L *
      (3 * B * placedMass f (nodeAt P f A R X) + ∑ i, m i * labelAt P f A R i X ^ 2) := by
  have he (i y) (hy : R X i y ≠ 0) : tapValue (R X) (nodeAt P f A R X) i ≤
      2 * B * nodeAt P f A R X y := by
    apply (n.net X).near hp y (fun z ↦ R X i z ^ 2)
    intro z
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (realDir_nn _ _ _))
      ((n.net X).scale_pos y).le).trans (hc i y hy z)
  refine (n.cost hl (by positivity : 0 < 2*B) he ht).trans ?_
  apply mul_le_mul_of_nonneg_left (n.price_cap hp hc hm)
  unfold allocationRate moveFactor
  positivity

end TapFamily

end CoulombBEC
