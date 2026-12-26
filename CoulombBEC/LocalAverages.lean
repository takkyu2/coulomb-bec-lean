module

public import CoulombBEC.UnitSampling

/-!
# Exact discrete averages compared to a further convolution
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

def roundingCost := 1 + 2*neutralMass 1

theorem roundingCost_pos : 0 < roundingCost :=
  add_pos zero_lt_one (mul_pos (by norm_num) (neutralMass_pos zero_lt_one))

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem draw_bound {G : Decision J → ℝ} {v : Bool}
    (h : ∀ y, G (some (.inl y)) = rowCloud b.side v (x-a y)) :
    draw (unitOrbit b a μ X i) G ≤
      siteConv (rowCloud b.side v) (cloudPDF b.side 1) (x-site X i) + 1/b.volume := by
  let F := siteConv (rowCloud b.side v) (cloudPDF b.side 1) (x-site X i)
  let M := sampleMass b.side a μ 1 (site X i)
  have hm : 1/2 ≤ M := (m.norm1 _).1
  have hp : 0 < M := lt_of_lt_of_le (by norm_num) hm
  have he : (draw (unitOrbit b a μ X i) G - F) * M =
      sampleSum a μ (sampleDiff b.side 1 v (site X i) x) := by
    have ha : (∑ y, F * (μ y * smearKernel b.side 1 (site X i-a y))) = F * M := by
      rw [← mul_sum]; rfl
    rw [sub_mul,← ha,draw,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [h y,m.orbit_sq,sampleDiff]
    change _ * (_ / M) * M - _ = _ * (_ * (_ - F))
    rw [mul_assoc,div_mul_cancel₀ _ hp.ne']
    ring
  change _ ≤ F + _
  rw [add_comm,← sub_le_iff_le_add,← mul_le_mul_iff_left₀ hp,he]
  refine (abs_le.mp (m.unit v (site X i) x)).2.trans ?_
  rw [div_mul_eq_mul_div]
  have hv := b.vol_pos
  field_simp
  linarith only [hm]

theorem read_estimate (X : Torus b.N) (i j : Fin b.N) (v : Decision J) :
    draw (unitOrbit b a μ X j)
      (cloudPair (orbitals b.side a) (greenKernel b.side 1) X i j v) ≤
    siteConv (rowCloud b.side v.isSome) (cloudPDF b.side 1)
      (landed a (site X i) v - site X j) + 1/b.volume :=
  m.draw_bound (orbital_read b.side_pos _ _ _ _ _)

theorem first_estimate (X : Torus b.N) (i j : Fin b.N) :
    draw (unitOrbit b a μ X i)
      (fun v ↦ cloudPair (orbitals b.side a) (greenKernel b.side 1) X i j v none) ≤
    rowCloud b.side true (relativeSite i j X) + 1/b.volume := by
  have he := m.read_estimate X j i none
  simp only [cloudPair_symm (trialList m.rad2 a)
    (greenKernel_int b.side_pos m.rad1) (greenKernel_even b.side_pos zero_lt_one)
    X i j _ none]
  rw [relativeSite,← rowCloud_even b.side_pos true (site X i-site X j),neg_sub]
  exact he

end SpatialRule

end CoulombBEC
