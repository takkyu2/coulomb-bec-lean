module

public import CoulombBEC.SampleMask

/-!
# Physical derivative cost of the square root of a sampled weight
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {s K : ℝ} {a : J → Site} {μ : J → ℝ}
    {g : Site → ℝ}

theorem positive_ray_cost {N : ℕ} {ℓ : ℝ} {Z : J → Torus N → ℝ}
    (hl : 0 < ℓ) (hz : ∀ y, BoxSmooth ℓ (Z y)) (X : Torus N)
    (hp : 0 < ∑ y, Z y X^2) :
    realDir ℓ (rayLength Z) X ≤ ∑ y, realDir ℓ (Z y) X := by
  have h0 : 0 < rayLength Z X := Real.sqrt_pos.mpr hp
  unfold realDir
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun a _ ↦ ?_
  have ht : Varies ℓ a X (rayLength Z)
      ((∑ y, Z y X * axisD ℓ a (Z y) X) / rayLength Z X) := by
    have he := (Varies.total fun y ↦ ((hz y).varies hl a X).squares).root hp
    simp only [mul_assoc,← mul_sum] at he
    rw [← mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact he
  rw [ht.value,div_pow,div_le_iff₀ (sq_pos_of_pos h0),rayLength_sq,mul_comm (∑ _, _)]
  exact sum_mul_sq_le_sq_mul_sq univ (fun y ↦ Z y X) (fun y ↦ axisD ℓ a (Z y) X)

def brush (b : Box) (a : J → Site) (μ : J → ℝ) (g : Site → ℝ) (i : Fin b.N)
    (y : J) : Torus b.N → ℝ := Real.sqrt (g (a y)) • unitEntry b a μ i y

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem brush_mass (hn : ∀ z, 0 < g z) (i : Fin b.N) (X : Torus b.N) :
    ∑ y, brush b a μ g i y X^2 = painted b.side a μ g (site X i) := by
  simp only [brush,Pi.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt (hn _).le,
    m.entry_sq,painted]

theorem brush_smooth (g : Site → ℝ) (i : Fin b.N) (y : J) :
    BoxSmooth b.side (brush b a μ g i y) := (m.entry_smooth i y).scale _

theorem brush_bound (hk : 1 ≤ K) (hc : ComparableWeight b.side K g)
    (hn : ∀ z, 0 < g z) (i : Fin b.N) (X : Torus b.N) :
    ∑ y, realDir b.side (brush b a μ g i y) X ≤
      K * g (site X i) * (entryCost * outerVolume) := by
  have hv := mul_le_mul_of_nonneg_left (m.high (R:=1) (by norm_num) (site X i)) entryCost_nn
  have hp := hn (site X i)
  have ht := zero_lt_one.trans_le hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  have he : realDir b.side (brush b a μ g i y) X =
      g (a y) * realDir b.side (unitEntry b a μ i y) X := by
    simp only [realDir,brush,(m.entry_smooth i y).d_scale b.side_pos,Pi.smul_apply,
      smul_eq_mul,mul_pow,Real.sq_sqrt (hn _).le,mul_sum]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (m.entry_cost X i y) (hn _).le).trans ?_
  by_cases hy : siteRadius b.side (site X i - a y) ≤ 1
  · exact mul_le_mul_of_nonneg_right (hc _ _ ((radius_flip _ _ _).trans_le hy))
      (mul_nonneg entryCost_nn (mul_nonneg (m.pos y).le (reached_nn ..)))
  simp [reached,hy]

end SpatialRule

end CoulombBEC
