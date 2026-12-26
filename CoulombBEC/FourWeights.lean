module

public import CoulombBEC.Normalization

/-!
# Quadratic comparison with two intersecting label sets and two retained groups
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {L K L' K' : Finset I}
    {P P' D Z H H' G G' F F' q : (I → A) → ℝ} {a d r s a' d' r' s' d₀ b v w l : ℝ}

structure SquareBound (L L' K K' : Finset I) (D P P' Z : (I → A) → ℝ) (c : ℝ) : Prop where
  end_nn : ∀ x, 0 ≤ Z x
  average : ∀ q : (I → A) → ℝ, (∀ x, 0 ≤ q x) → Uses (K ∪ K') q →
    ∀ W : (I → A) → (I → A) → (I → A) → ℝ,
      (∀ x y z, D x ≠ 0 → P y ≠ 0 → P' z ≠ 0 → W x y z ≤ q (patch K z y)) →
    (𝔼 x, D x * pairInsert L L' D P P' W x) ≤ exp c * (𝔼 x, q x * Z x)

theorem Comparison.square (h : Comparison L K P H G a r) (hD : Comparison L K D H F d s)
    (h' : Comparison L' K' P' H' G' a' r') (hD' : Comparison L' K' D H' F' d' s')
    (hs : Uses K G) (ht : Uses K' G') (hd : Disjoint K K')
    (ho : RatioBand (𝔼 x, D x) ((𝔼 x, F x)*(𝔼 x, F' x)*d₀) v)
    (hb : 0 ≤ b) (hz : ∀ x, 0 ≤ Z x)
    (hZ : ∀ q : (I → A) → ℝ, (∀ x, 0 ≤ q x) → Uses (K ∪ K') q →
      RatioBand (𝔼 x, q x * Z x) ((𝔼 x, q x * (G x * G' x))*b) w)
    (hl : d₀ * a * a' ≤ exp l * (d * d' * b)) :
    SquareBound L L' K K' D P P' Z (fullLoss r s r' s' v w l) := by
  refine ⟨hz,fun q hq hu W hw ↦ ?_⟩
  have he := normalise_four (r:=r) (s:=s) (r':=r') (s':=s')
    (Finset.expect_nonneg fun x _ ↦ hD.active x)
    (Finset.expect_nonneg fun x _ ↦ hD'.active x)
    hD.tags hD'.tags h.tags h'.tags hb
    (Finset.expect_nonneg fun x _ ↦ mul_nonneg (hq x) (mul_nonneg (h.active x) (h'.active x)))
    ho (hZ q hq hu) hl
  refine le_trans ?_ he
  rw [expect_mul]
  apply expect_le_expect
  intro x _
  by_cases hx : D x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (h.twice hD h' hD' hs ht hd hq hu W hw x hx)
    (hD.original x)

end CoulombBEC
