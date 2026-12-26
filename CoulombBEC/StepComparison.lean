module

public import CoulombBEC.SpatialSteps

/-!
# A common bound on the derivative and value of near-node selection amplitudes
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

namespace SpatialRule
variable (m : SpatialRule b s a μ) (k : LightWalk b R κ)
include m k

theorem step_comp (hf : ∀ y, f y ≤ b.density * μ y) (y z : J) :
    nodeScale (links b a μ κ) f y * (μ z * reached b.side 8 (a y - a z)) ≤
      linkScale * links b a μ κ y z := by
  have hr : nodeScale (links b a μ κ) f y ≤ b.density * μ y * 4 := by
    rw [nodeScale]
    linarith only [m.links_sum k y,hf y]
  unfold reached
  split
  next hx =>
    have hv : 0 < cloudHeight 16 := cloudHeight_pos (by norm_num)
    rw [mul_one]
    refine (mul_le_mul_of_nonneg_right hr (m.pos z).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.links_local k y z hx).le linkScale_pos.le)
    unfold linkScale
    apply le_of_eq
    field_simp
  · rw [mul_zero,mul_zero]
    exact (mul_pos linkScale_pos (m.links_pos k y z)).le

theorem step_cloud (hf : ∀ y, f y ≤ b.density * μ y) (hp : ∀ y, 0 ≤ f y) (X : Torus b.N) :
    cloudControl b.side (links b a μ κ) f (unitOrbit b a μ) X linkBudget := by
  intro i y hy z
  have h0 := m.orbit_near hy
  have hn : 0 ≤ nodeScale (links b a μ κ) f y :=
    add_nonneg (sum_nonneg fun z _ ↦ (m.links_pos k y z).le) (hp y)
  have he : reached b.side 1 (site X i-a z) ≤ reached b.side 8 (a y-a z) := by
    refine reached_mono fun ht ↦ ?_
    have h := siteRadius_sub b.side_pos (a y) (a z) (site X i)
    rw [radius_flip _ (a y) (site X i),radius_flip _ (a z) (site X i)] at h
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ((m.orbit_cost X i z).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (m.pos z).le)
      orbitCost_pos.le)) hn) ?_
  rw [mul_left_comm,linkBudget,mul_comm linkScale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (m.step_comp k hf y z) orbitCost_pos.le

end SpatialRule

end CoulombBEC
