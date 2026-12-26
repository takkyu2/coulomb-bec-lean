module

public import CoulombBEC.SingleFloor
public import CoulombBEC.LocalGain
public import CoulombBEC.SamplingCost

/-!
# Local repulsion retained by a smooth trial on arbitrary labelled tests
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {M : Fin b.N → Torus b.N → ℝ} {E : ℝ} {H : Torus b.N → ℝ}

def smoothingFee := trialBudget + 2 * (orbitCost * outerVolume)

theorem smoothingFee_nn : 0 ≤ smoothingFee :=
  add_nonneg trialBudget_nn (mul_nonneg zero_le_two (mul_pos orbitCost_pos outerVolume_pos).le)

def closeFee := smoothingFee + roundingCost/2

theorem closeFee_pos : 0 < closeFee :=
  add_pos_of_nonneg_of_pos smoothingFee_nn (half_pos roundingCost_pos)

def maskBill {N : ℕ} (ℓ c : ℝ) (M : Fin N → Torus N → ℝ) (X : Torus N) :=
  ∑ i, (3 * realDir ℓ (M i) X + c * M i X^2)

def directedPairs (b : Box) (s : ℝ) (M : Fin b.N → Torus b.N → ℝ) (X : Torus b.N) :=
  markedLoad (closePair b s X) (fun i ↦ M i X)

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem orbit_price (i : Fin b.N) (X : Torus b.N) :
    (∑ y, realDir b.side (fun Y ↦ unitOrbit b a μ Y i y) X) ≤ orbitCost * outerVolume := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.high (R:=1) (by norm_num)
    (site X i)) orbitCost_pos.le)
  rw [mul_sum]
  exact sum_le_sum fun y _ ↦ (le_add_of_nonneg_left (sq_nonneg _)).trans (m.orbit_cost X i y)

theorem orbit_bill (M : Fin b.N → Torus b.N → ℝ) (X : Torus b.N) :
    markExpense b.side trialBudget M (fun i Y ↦ unitOrbit b a μ Y i) X ≤
      maskBill b.side smoothingFee M X := by
  exact sum_le_sum fun i _ ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (m.orbit_price i X) zero_le_two)) (sq_nonneg _))

theorem close_price (hg : innerGain s) (ha : ∀ i X, M i X^2 ≤ 1/2) :
    let R := fun i Y ↦ unitOrbit b a μ Y i
    ∀ᵐ X, rowInteraction (cloudPair (orbitals b.side a) (greenKernel b.side 1) X)
      (markedTicket M R X) (markedTicket M R X) ≤
      (∑ i, ∑ j ∈ univ.erase i, greenKernel b.side 1 (relativeSite i j X)) +
      2 * (b.density * roundingCost) * (∑ i, M i X^2) - directedPairs b s M X := by
  intro R
  filter_upwards [m.first_gain hg le_rfl,m.second_gain le_rfl] with X hx hy
  have ht := local_pair_sum (H:=cloudPair (orbitals b.side a) (greenKernel b.side 1) X)
    (a:=fun i ↦ M i X) (r:=unitOrbit b a μ X) 0 (roundingCost/b.volume) 1 (closePair b s X)
    (fun i ↦ local_ticket (by simpa [moveFactor] using ha i X) (m.orbit_mass X i)) hx hy
  rw [Fintype.card_fin,show moveFactor 0 = 1 by norm_num [moveFactor],mul_one,one_mul,one_mul] at ht
  have hd : (↑(b.N-1):ℝ)*(roundingCost/b.volume) ≤ b.density*roundingCost := by
    refine (mul_le_mul_of_nonneg_right (show (↑(b.N-1):ℝ) ≤ b.N by
      exact_mod_cast Nat.sub_le b.N 1) (div_nonneg roundingCost_pos.le b.vol_pos.le)).trans_eq ?_
    rw [Box.density]; ring
  exact ht.trans (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd zero_le_two)
    (sum_nonneg fun i _ ↦ sq_nonneg (M i X)))) le_rfl)

end SpatialRule

theorem Bottom.close_floor (h : Bottom b E)
    (hs : 0 < s) (ht : s < 1) (hl : 40 < b.side/2) (hg : innerGain s)
    (hm : ∀ i, BoxSmooth b.side (M i)) (ha : ∀ i X, M i X^2 ≤ 1/2)
    (hc : Continuous H)
    (hw : ∀ X, H X + maskBill b.side closeFee M X ≤
      (4*b.density)⁻¹ * directedPairs b s M X) :
    TestFloor b.side E (pairPotential b (greenKernel b.side 1) - H) := by
  obtain ⟨t,μ,m⟩ := spatial_rule hs ht hl
  let a := fun y : t ↦ (y:Site)
  have hu := green_kernel (b:=b) zero_lt_one m.rad1
  refine h.single_floor (R:=fun i Y ↦ unitOrbit b a μ Y i)
    hu (greenKernel_even b.side_pos zero_lt_one) (trialList m.rad2 a) hm m.orbit_smooth ha
    (fun i X ↦ m.orbit_mass X i) (hu.integrable.sub (cont_int hc)) ?_
  filter_upwards [m.close_price hg ha] with X hx
  refine (add_le_add (m.orbit_bill M X) (mul_le_mul_of_nonneg_left hx
    (inv_nonneg.mpr (mul_pos (by norm_num) b.density_pos).le))).trans ?_
  have hb : maskBill b.side closeFee M X = maskBill b.side smoothingFee M X +
      roundingCost/2 * (∑ i, M i X^2) := by
    rw [maskBill,maskBill,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [closeFee]; ring
  have he : (4*b.density)⁻¹ * (2 * (b.density*roundingCost) * (∑ i, M i X^2)) =
      roundingCost/2 * (∑ i, M i X^2) := by
    have := b.density_pos
    field_simp
    ring
  rw [mul_sub,mul_add,he,Pi.sub_apply,pairPotential]
  linarith only [hw X,hb]

end CoulombBEC
