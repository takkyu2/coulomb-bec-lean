module

public import CoulombBEC.SamplingCost

/-!
# A reversible local walk with an arbitrarily small uniform positive part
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

def links (b : Box) (a : J → Site) (μ : J → ℝ) (κ : ℝ) (y z : J) :=
  b.density * μ y * (μ z * (smearKernel b.side 16 (a y-a z) + κ))

def linkScale := 4 / cloudHeight 16
def linkBudget := linkScale * orbitCost

theorem linkScale_pos : 0 < linkScale := div_pos (by norm_num) (cloudHeight_pos (by norm_num))
theorem linkBudget_pos : 0 < linkBudget := mul_pos linkScale_pos orbitCost_pos

theorem pointCost_pos : 0 < pointAverageCost 1 := by
  have := regularGreenCost_pos 1
  have := cloudHeight_pos zero_lt_one
  unfold pointAverageCost
  positivity

structure LightWalk (b : Box) (R κ : ℝ) : Prop where
  pos : 0 < κ
  total : b.volume * κ ≤ 1
  cut : b.volume * κ ≤ 1/R
  error : b.volume * κ * (2*pointAverageCost 1) ≤ neutralMass 16 / (8*b.volume)

theorem light_walk (b : Box) (hr : 0 < R) : ∃ κ, LightWalk b R κ := by
  have hc := pointCost_pos
  have hv := b.vol_pos
  have hm : 0 < neutralMass 16 := neutralMass_pos (by norm_num)
  let t := min 1 (min (1/R) (neutralMass 16 / (8*b.volume) / (2*pointAverageCost 1)))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t/b.volume,div_pos ht hv,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ hv.ne']; exact min_le_left _ _
  · rw [mul_div_cancel₀ _ hv.ne']; exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [mul_div_cancel₀ _ hv.ne',← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)

omit [Fintype J] in
theorem links_symm (b : Box) (a : J → Site) (μ : J → ℝ) (κ : ℝ) (y z : J) :
    links b a μ κ y z = links b a μ κ z y := by
  unfold links
  rw [← smear_even b.side 16 (a y-a z),neg_sub]
  ring

namespace SpatialRule
variable (m : SpatialRule b s a μ) (k : LightWalk b R κ)
include m k

theorem links_pos (y z : J) : 0 < links b a μ κ y z :=
  mul_pos (mul_pos b.density_pos (m.pos y)) (mul_pos (m.pos z)
    (add_pos_of_nonneg_of_pos (smear_bounds (by norm_num) _ _).1 k.pos))

theorem links_sum (y : J) :
    ∑ z, links b a μ κ y z ≤ b.density * μ y * 3 := by
  unfold links
  rw [← mul_sum]
  simp only [mul_add,sum_add_distrib,← sum_mul,m.total]
  rw [← mul_add]
  have hm := (m.norm16 (a y)).2
  unfold sampleMass at hm
  exact mul_le_mul_of_nonneg_left (by linarith only [hm,k.total])
    (mul_pos b.density_pos (m.pos y)).le

theorem links_local (y z : J) (h : siteRadius b.side (a y-a z) ≤ 8) :
    b.density * μ y * (μ z * cloudHeight 16) < links b a μ κ y z := by
  rw [links,smearKernel,smearRad_near (by norm_num) (radius_nn b.side_pos _) (by linarith)]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ k.pos) (m.pos z))
    (mul_pos b.density_pos (m.pos y))

end SpatialRule

end CoulombBEC
