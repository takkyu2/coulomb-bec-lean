module

public import CoulombBEC.UnitSampling

/-!
# A derivative budget supported on centres within unit distance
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

def entryCost := cloudHeight 1 * (2*bumpExpense 1)
def orbitCost := 2*cloudHeight 1 + 4*(entryCost + 2*cloudHeight 1*(entryCost*outerVolume))

theorem entryCost_nn : 0 ≤ entryCost :=
  mul_nonneg (cloudHeight_pos zero_lt_one).le (mul_nonneg (by norm_num) (bumpExpense_nn _))

theorem orbitCost_pos : 0 < orbitCost := by
  have := cloudHeight_pos zero_lt_one
  have := entryCost_nn
  have := outerVolume_pos
  unfold orbitCost
  positivity

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem entry_cost (X : Torus b.N) (i : Fin b.N) (y : J) :
    realDir b.side (unitEntry b a μ i y) X ≤ entryCost *
      (μ y * reached b.side 1 (site X i-a y)) := by
  have hb := sampleBump_smooth b.side_pos zero_lt_one m.rad1 i (a y)
  have hc := mul_nonneg (m.pos y).le (cloudHeight_pos zero_lt_one).le
  simp only [realDir,unitEntry,hb.d_scale b.side_pos,Pi.smul_apply,smul_eq_mul,
    mul_pow,Real.sq_sqrt hc,← mul_sum]
  unfold entryCost
  refine (mul_le_mul_of_nonneg_left
    (sampleBump_cost b.side_pos zero_lt_one m.rad1 i (a y) X) hc).trans ?_
  exact le_of_eq (by ring)

theorem entry_total (X : Torus b.N) (i : Fin b.N) :
    ∑ y, realDir b.side (unitEntry b a μ i y) X ≤ entryCost * outerVolume := by
  refine (sum_le_sum (s:=univ) fun y _ ↦ m.entry_cost X i y).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (m.high (by norm_num) _) entryCost_nn

theorem orbit_cost (X : Torus b.N) (i : Fin b.N) (y : J) :
    unitOrbit b a μ X i y ^2 + realDir b.side (fun Y ↦ unitOrbit b a μ Y i y) X ≤
      orbitCost * (μ y * reached b.side 1 (site X i-a y)) := by
  have hv := m.orbit_bound X i y
  have ha := rayCoord_cost (m.entry_smooth i) (m.entry_low i) b.side_pos y X
  have hs := m.entry_total X i
  have hn := sum_nonneg (s:=univ) (fun z _ ↦ realDir_nn b.side (unitEntry b a μ i z) X)
  refine (add_le_add hv ha).trans ?_
  unfold orbitCost
  have hk := mul_le_mul hv hs hn (mul_nonneg (mul_nonneg (by norm_num) (cloudHeight_pos zero_lt_one).le)
    (mul_nonneg (m.pos y).le (reached_nn _ _ _)))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (m.entry_cost X i y) hk) (by norm_num : (0:ℝ) ≤ 4))).trans ?_
  exact le_of_eq (by ring)

end SpatialRule

end CoulombBEC
