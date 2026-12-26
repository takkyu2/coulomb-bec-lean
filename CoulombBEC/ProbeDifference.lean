module

public import CoulombBEC.ClosePlacement
public import CoulombBEC.ProbeComparison

/-!
# A change of the potential at a cloud costs only short-range counts
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {x : Site} {i : Fin b.N} {X : Torus b.N}

def probeToll (b : Box) (x : Site) :=
  2 * dropHeight 1 * reached b.side 3 x + roundingCost / b.volume

theorem probeToll_nn (b : Box) (x : Site) : 0 ≤ probeToll b x :=
  add_nonneg (mul_nonneg (mul_pos zero_lt_two (dropHeight_pos zero_lt_one)).le
    (reached_nn _ _ _)) (div_pos roundingCost_pos b.vol_pos).le

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem draw_error {G : Decision J → ℝ} {v : Bool}
    (h : ∀ y, G (some (.inl y)) = rowCloud b.side v (x-a y)) :
    |draw (unitOrbit b a μ X i) G -
      siteConv (rowCloud b.side v) (cloudPDF b.side 1) (x-site X i)| ≤ 1/b.volume := by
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
  have hM (a : ℝ) : |a| * M = |a*M| := by rw [abs_mul,abs_of_pos hp]
  rw [← mul_le_mul_iff_left₀ hp,hM,he]
  refine (m.unit v (site X i) x).trans ?_
  have hv := b.vol_pos
  field_simp
  linarith only [hm]

theorem unit_error (X : Torus b.N) (i : Fin b.N) (x : Site) :
    |draw (unitOrbit b a μ X i)
      (fun v ↦ rowCloud b.side v.isSome (landed a (site X i) v - x)) -
        oneCloud b.side (site X i-x)| ≤ probeToll b (site X i-x) := by
  have he := m.draw_error (i:=i) (X:=X) (x:=x) (v:=true)
    (G:=fun v ↦ rowCloud b.side v.isSome (landed a (site X i) v - x)) (fun y ↦ by
      change rowCloud b.side true (a y-x) = _
      rw [← rowCloud_even b.side_pos true (a y-x),neg_sub])
  rw [← siteConv_even (rowCloud_even b.side_pos true) (cloudPDF_even _ _) (x-site X i),
    neg_sub] at he
  let z := site X i - x
  have h₁ := rowCloud_drop m.rad1 zero_lt_one m.rad1 true z
  have h₂ := rowCloud_drop m.rad1 zero_lt_one m.rad1 false z
  have h₃ := rowCloud_raise m.rad1 true z
  have h₄ := rowCloud_raise m.rad1 false z
  have hn := div_nonneg (neutralMass_pos zero_lt_one).le b.vol_pos.le
  have hp := mul_nonneg (dropHeight_pos zero_lt_one).le (reached_nn b.side 3 z)
  change |_ - siteConv (rowCloud b.side true) (cloudPDF b.side 1) z| ≤ _ at he
  have hu := abs_le.mp he
  change |_ - rowCloud b.side false z| ≤ probeToll b z
  change rowCloud b.side false z ≤ rowCloud b.side true z + _ at h₂
  change rowCloud b.side true z ≤ rowCloud b.side false z + _ at h₄
  have ha : (1:ℝ)+2=3 := by norm_num
  rw [ha] at h₁ h₂
  rw [probeToll,roundingCost,add_div,mul_div_assoc]
  apply abs_le.mpr
  constructor
  · linarith only [hu.1,h₁,h₂,hn]
  · linarith only [hu.2,h₃,h₄,hp]

end SpatialRule

end CoulombBEC
