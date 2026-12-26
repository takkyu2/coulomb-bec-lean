module

public import CoulombBEC.LocalAbsorption
public import CoulombBEC.StepLaplacian

/-!
# The full row estimates for the continuous point potential on a positive spatial rule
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
variable {f : J → ℝ} {κ : ℝ}
variable {h : J → ℝ} {r C : ℝ}

def transportGain (b : Box) (μ h : J → ℝ) :=
  b.density * neutralGain b * ∑ y, μ y * h y

theorem step_sum (m : SpatialRule b s a μ) (k : LightWalk b R κ) (hh : ∀ y, 0 ≤ h y)
    (w : Bool) (x : Site) :
    ∑ y, h y * networkL (links b a μ κ) (fun z ↦ rowCloud b.side w (x-a z)) y ≤
      -transportGain b μ h + b.density * stepLoss * spatialMean b.side a μ h 18 x := by
  refine le_trans (sum_le_sum (s:=univ) fun y _ ↦
    mul_le_mul_of_nonneg_left (step_drop m k w x y) (hh y)) ?_
  unfold transportGain spatialMean
  rw [mul_sum,mul_sum,← Finset.sum_neg_distrib,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun _ _ ↦ by ring)

variable [DecidableEq J] {A : Fin b.N → ℝ}

theorem step_rows (m : SpatialRule b s a μ) (k : LightWalk b R κ)
    (hf : ∀ y, f y ≤ b.density * μ y)
    (n : TapNet (links b a μ κ) f A (unitOrbit b a μ X))
    (hb : pointAverageCost 1 ≤ C) (hc : stepLoss * farMean ≤ C)
    (ht : stepLoss * outerVolume ≤ C) :
    let h := nodeValue (links b a μ κ) f A (unitOrbit b a μ X)
    RowControl (links b a μ κ) (cloudRow (orbitals b.side a) (greenKernel b.side 1) X)
      (unitOrbit b a μ X) h C b.density (transportGain b μ h) := by
  intro h
  have hp (y : J) : 0 ≤ h y := (n.strict y).1.le
  have hu (y : J) : h y ≤ 1 := (n.strict y).2.le
  have hd := mul_pos b.density_pos stepLoss_pos
  constructor
  · intro i v y
    rw [orbital_row b.side_pos]
    exact (rowCloud_bound m.rad1 _ _).trans hb
  · intro i
    rw [orbital_row b.side_pos]
    refine (step_sum m k hp false (site X i)).trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left
      (mean_orbit m hp (mean_local m k hf n) X i) hd.le).trans ?_
    rw [← mul_assoc,mul_assoc b.density]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc b.density_pos.le)
      (sum_nonneg fun y _ ↦ mul_nonneg (sq_nonneg _) (hp y))
  · intro i w
    rw [orbital_row b.side_pos]
    refine (step_sum m k hp true (landed a (site X i) (some w))).trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left (mean_upper m hu _) hd.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht b.density_pos.le

end CoulombBEC
