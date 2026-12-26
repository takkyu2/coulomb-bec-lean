module

public import CoulombBEC.LocalAverages
public import CoulombBEC.Clearance

/-!
# Repulsive gain for a close pair and uniform upper bounds after either draw
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant
variable {i j : Fin b.N} {X : Torus b.N}
variable {C : ℝ}

def closePair (b : Box) (s : ℝ) (X : Torus b.N) (i j : Fin b.N) :=
  reached b.side s (relativeSite i j X)

def innerGain (s : ℝ) := ∀ r : ℝ, 0 < r → r ≤ s → 1 ≤ lossRad 1 r

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem first_gain (hg : innerGain s) (hc : roundingCost ≤ C) :
    ∀ᵐ X, ∀ i j, i ≠ j → draw (unitOrbit b a μ X i)
      (fun v ↦ cloudPair (orbitals b.side a) (greenKernel b.side 1) X i j v none) ≤
    greenKernel b.side 1 (relativeSite i j X) +
      (C/b.volume - 1*closePair b s X i j) := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun hij ↦ ?_
  filter_upwards [clearance_ae (N:=b.N) b.side_pos,
    (relativeSite_preserving hij).quasiMeasurePreserving.ae (double_raise m.rad1)] with X hx hy
  have hh : closePair b s X i j ≤ lossKernel b.side 1 (relativeSite i j X) := by
    unfold closePair reached lossKernel
    split
    next hs =>
      refine hg _ ?_ hs
      simpa only [mul_zero,sep] using hx i j hij
    · exact loss_nn zero_lt_one (radius_nn b.side_pos _)
  refine (m.first_estimate X i j).trans ?_
  have he := div_le_div_of_nonneg_right hc b.vol_pos.le
  rw [roundingCost,add_div] at he
  linarith only [he,hh,hy]

theorem second_gain (hc : roundingCost ≤ C) :
    ∀ᵐ X, ∀ i j, i ≠ j → ∀ v, draw (unitOrbit b a μ X j)
      (cloudPair (orbitals b.side a) (greenKernel b.side 1) X i j v) ≤
    cloudPair (orbitals b.side a) (greenKernel b.side 1) X i j v none + C/b.volume := by
  have he := div_le_div_of_nonneg_right hc b.vol_pos.le
  rw [roundingCost,add_div,mul_div_assoc] at he
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun hij ↦ ?_
  filter_upwards [(relativeSite_preserving hij).quasiMeasurePreserving.ae
    (double_raise m.rad1)] with X hy
  intro v
  refine (m.read_estimate X i j v).trans ?_
  cases v
  · change rowCloud b.side true (relativeSite i j X) + 1 / b.volume ≤
      greenKernel b.side 1 (relativeSite i j X) + C / b.volume
    rw [mul_div_assoc] at hy
    have hh : 0 ≤ lossKernel b.side 1 (relativeSite i j X) :=
      loss_nn zero_lt_one (radius_nn b.side_pos _)
    linarith only [he,hh,hy]
  next w =>
    rw [orbital_left m.rad2]
    let z := landed a (site X i) (some w) - site X j
    have h1 := rowCloud_raise m.rad1 false z
    have h2 := rowCloud_raise m.rad1 true z
    change rowCloud b.side true z ≤ oneCloud b.side z + _ at h1
    change siteConv (rowCloud b.side true) (cloudPDF b.side 1) z + _ ≤
      oneCloud b.side z + C/b.volume
    linarith only [h1,h2,he]

end SpatialRule

end CoulombBEC
