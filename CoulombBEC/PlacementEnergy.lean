module

public import CoulombBEC.PairPlacement
public import CoulombBEC.AbsorbPrice

/-!
# Reassemble all energy and derivative costs in the original scaling
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {J : Type} [Fintype J] [DecidableEq J] {P : J → J → ℝ}
    {A : Torus b.N → Fin b.N → ℝ} {R : Torus b.N → Fin b.N → J → ℝ}
    {f : J → ℝ} {X : Torus b.N} {W : Fin b.N → Fin b.N → ℝ}
    {U : Site → ℝ} {D : J → Site → ℂ} {L c C Z γ B δ u : ℝ}

theorem TapFamily.rates (n : TapFamily b.side P f A R)
    (ha : ∀ i, u ≤ A X i^2 * (1+δ/b.density*closeWeight W i)) :
    u * (∑ i, tapValue (R X) (nodeAt P f A R X) i) ≤
      placedMass f (nodeAt P f A R X) +
        δ/b.density * markedLoad W (fun i ↦ labelAt P f A R i X) := by
  rw [← n.squared,markedLoad,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [n.mark_sq]
  refine (mul_le_mul_of_nonneg_right (ha i) ((n.net X).tap_bounds i).1.le).trans
    (le_of_eq ?_)
  unfold nodeAt
  ring

theorem TapFamily.place_cost (n : TapFamily b.side P f A R)
    (hd : 1 ≤ b.density) (hp : 0 < B) (hk : 0 ≤ C) (hw : ∀ i j, 0 ≤ W i j)
    (hL : ∀ y, SiteTrial b.side c (D y)) (hu : Integrable U volume) (he : ∀ z, U (-z) = U z)
    (hU : 0 < u) (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2)
    (ha : ∀ i, u ≤ A X i^2 * (1+δ/b.density*closeWeight W i))
    (hm : ∀ i, realDir b.side (fun Y ↦ A Y i) X ≤
      δ/b.density*C*closeWeight W i * A X i^2)
    (hs : 4 * allocationRate (2*B) L * δ * C + 2*C*(δ/u) ≤ γ*moveFactor L)
    (hr : cloudControl b.side P f R X B)
    (hc : RowControl P (cloudRow D U X) (R X) (nodeAt P f A R X) C b.density Z)
    (hg : ∀ i j, i ≠ j → draw (R X i) (fun v ↦ cloudPair D U X i j v none) ≤
      U (relativeSite i j X) + (C/b.volume-γ*W i j))
    (hv : ∀ i j, i ≠ j → ∀ v, draw (R X j) (cloudPair D U X i j v) ≤
      cloudPair D U X i j v none + C/b.volume) :
    placing b c (twins D) U (allocate P f A R L) X ≤ pairPotential b U X -
      (b.volume/2*Z - drawTax C B c L u * placedMass f (nodeAt P f A R X)) := by
  let m := fun i ↦ labelAt P f A R i X
  have hW : 0 ≤ markedLoad W m :=
    sum_nonneg fun i _ ↦ mul_nonneg (sum_nonneg fun _ _ ↦ hw i _) (sq_nonneg _)
  have ht' := n.rates (b:=b) ha
  have hx := n.local_selection b.side_pos hp hr ht
    (m:=fun i ↦ δ/b.density*C*closeWeight W i) hm
  have hy := n.pair_cost ht hL hu he b.density_pos.le hk hc hg hv
  have heq : ∑ i, δ/b.density*C*closeWeight W i * labelAt P f A R i X ^2 =
      δ/b.density*C*markedLoad W m := by
    simp only [markedLoad,m,mul_sum,mul_assoc]
  rw [heq] at hx
  have hN : b.volume*b.density = (b.N:ℝ) := mul_div_cancel₀ _ b.vol_pos.ne'
  have he' : (↑(b.N-1):ℝ)*(C/b.volume) ≤ b.density*C := by
    refine (mul_le_mul_of_nonneg_right (show (↑(b.N-1):ℝ) ≤ b.N by
      exact_mod_cast Nat.sub_le b.N 1) (div_nonneg hk b.vol_pos.le)).trans (le_of_eq ?_)
    unfold Box.density
    ring
  have hh := absorb_price (c:=c) hd hN (n.net X).outgoing.le hW hU hk he' ht' hs hx hy
  unfold placing placementPrice
  change _ + ((∑ i, ∑ v, relocationFee c v * movedLaw P f A R L X i v) + _) ≤ _
  rw [choice_fee n ht]
  exact hh

end CoulombBEC
