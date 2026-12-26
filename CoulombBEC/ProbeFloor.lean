module

public import CoulombBEC.CloudProbe

/-!
# An energy inequality testing an arbitrary family of potential differences
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ}
    {M : Fin b.N → Torus b.N → ℝ} {P : Fin b.N → Torus b.N → J → ℝ}
    {A : Torus b.N → Fin b.N → Q → ℝ} {H : Torus b.N → ℝ} {E : ℝ}

def probingFee (b : Box) (a : J → Site) (e : Q → J → ℝ) (M : Fin b.N → Torus b.N → ℝ)
    (P : Fin b.N → Torus b.N → J → ℝ) (X : Torus b.N) :=
  2 * markExpense b.side trialBudget M P X + roundingCost * (∑ i, M i X^2) +
    pointAverageCost 1 * 2 * (Fintype.card Q:ℝ) +
    (∑ i, ∑ q, cloudDeviation b a e X i q) +
    b.density * ∑ q, ∑ r, mutualProbes b.side a e q r

structure Perturb (b : Box) (a : J → Site) (μ : J → ℝ) (e : Q → J → ℝ)
    (M : Fin b.N → Torus b.N → ℝ) (P : Fin b.N → Torus b.N → J → ℝ)
    (A : Torus b.N → Fin b.N → Q → ℝ) : Prop where
  signal : ∀ q, ∑ y, |e q y| ≤ 2
  selection : ∀ i, BoxSmooth b.side (M i)
  orbit : ∀ i y, BoxSmooth b.side (fun X ↦ P i X y)
  half : ∀ i X, M i X^2 ≤ 1/2
  law : ∀ i X, ∑ y, P i X y^2 = 1
  balance : ∀ i X, Rebalance (M i X) (P i X) (unitOrbit b a μ X i) (A X i) e
  size : ∀ X q, ∑ i, |A X i q| ≤ b.density

theorem Perturb.price (p : Perturb b a μ e M P A) (m : SpatialRule b s a μ)
    (hg : innerGain s) :
    ∀ᵐ X, rowInteraction (cloudPair (orbitals b.side a) (greenKernel b.side 1) X)
      (markedTicket M P X) (markedTicket M P X) ≤
    (∑ i, ∑ j ∈ univ.erase i, greenKernel b.side 1 (relativeSite i j X)) +
    2*b.density*(probingFee b a e M P X - 2 * markExpense b.side trialBudget M P X -
        ∑ q, totalPulse (A X) q * cloudMeter b a e q X) := by
  filter_upwards [m.close_price hg p.half] with X hx
  have he := probe_comparison (H:=cloudPair (orbitals b.side a) (greenKernel b.side 1) X)
    (W:=cloudReading b a e X) (B:=pointAverageCost 1 * 2) (D:=mutualProbes b.side a e)
    (cloudPair_symm (trialList m.rad2 a) (greenKernel_int b.side_pos m.rad1)
      (greenKernel_even b.side_pos zero_lt_one) X) b.density_pos.le
    (mul_nonneg pointCost_pos.le zero_le_two)
    (fun i ↦ p.half i X) (m.orbit_mass X) (fun i ↦ p.law i X)
    (fun i ↦ p.balance i X) (p.size X)
    (fun i j q v ↦ sum_congr rfl fun y _ ↦ congrArg (· * e q y)
      (orbital_read b.side_pos a X i j v y))
    (fun i q v ↦ cloudSignal_le m.rad1 p.signal _ _ _) (m.cloud_readout e X)
    (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ abs_nonneg _)
  have hn : 0 ≤ directedPairs b s M X := by
    unfold directedPairs markedLoad closeWeight closePair
    exact sum_nonneg fun _ _ ↦ mul_nonneg (sum_nonneg fun _ _ ↦ reached_nn _ _ _) (sq_nonneg _)
  rw [meter_benefit] at he
  refine he.trans ((add_le_add (hx.trans (sub_le_self _ hn)) le_rfl).trans_eq ?_)
  rw [probeBudget,probingFee]
  ring

theorem Bottom.probe_floor (h : Bottom b E) (p : Perturb b a μ e M P A)
    (m : SpatialRule b s a μ) (hg : innerGain s)
    (hc : Continuous H)
    (hw : ∀ X, 2 * H X + probingFee b a e M P X ≤
      ∑ q, totalPulse (A X) q * cloudMeter b a e q X) :
    TestFloor b.side E (pairPotential b (greenKernel b.side 1) - H) := by
  have hu := green_kernel (b:=b) zero_lt_one m.rad1
  refine h.single_floor hu (greenKernel_even b.side_pos zero_lt_one) (trialList m.rad2 a)
    p.selection p.orbit p.half p.law (hu.integrable.sub (cont_int hc)) ?_
  filter_upwards [p.price m hg] with X hx
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx
    (inv_nonneg.mpr (mul_pos (by norm_num) b.density_pos).le))).trans ?_
  have he : (4*b.density)⁻¹ * (2*b.density) = 1/2 := by
    have := b.density_pos
    field_simp
    ring
  rw [mul_add,← mul_assoc (4*b.density)⁻¹,he,Pi.sub_apply,pairPotential]
  linarith only [hw X]

end CoulombBEC
