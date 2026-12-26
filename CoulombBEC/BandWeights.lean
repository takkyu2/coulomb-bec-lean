module

public import CoulombBEC.PhysicalBand

/-!
# Green estimates at the actual separation, uniform through both cutoff layers
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ s R ε r : ℝ} {i j : Fin N} {X : Torus N}

def bandBudget (n : ℕ) :=
  (2:ℝ)^n * ((2 * shapeCost 2 n bumpShape) * shapeCost 2 n ringShape)

theorem bandBudget_nn (n : ℕ) : 0 ≤ bandBudget n := by
  have hb := shapeCost_nn bump_local zero_le_two n
  have hg := shapeCost_nn ring_local zero_le_two n
  unfold bandBudget
  positivity

namespace ScalePoint
variable (x : ScalePoint N)

theorem bump_size (hs : 0 < s) (hu : s < x.side/2) (hr : x.r = sep x.side i j x.pos)
    (n : ℕ) : x.size n (scaledShape x.side s i j bumpShape) ≤ shapeCost 2 n bumpShape := by
  by_cases he : s < sep x.side i j x.pos
  · rw [(x.weights_zero (bump_local.outside x.hl hs he) n).1]
    exact shapeCost_nn bump_local zero_le_two n
  exact x.size_shape bump_local hs hu ((div_le_iff₀ hs).mpr (by linarith)) i j n

theorem band_mask_size (hc : CutBand x.side R ε) (hr : x.r = sep x.side i j x.pos)
    (n : ℕ) : x.size n (bandMask x.side R ε i j) ≤ 2*shapeCost 2 n bumpShape := by
  have hi := hc.ordered.trans_lt hc.outer
  have hf := bump_local.scaled x.hl hc.small hi i j
  refine (x.size_add (bump_local.scaled x.hl hc.pos hc.outer i j) (hf.scale _) n).trans ?_
  rw [(x.weights_scale hf _ n).1,norm_neg,norm_one,one_mul,two_mul]
  exact add_le_add (x.bump_size hc.pos hc.outer hr n) (x.bump_size hc.small hi hr n)

theorem band_size (hc : CutBand x.side R ε) (hr : x.r = sep x.side i j x.pos)
    (n : ℕ) : x.size n (bandGreen x.side R ε i j) ≤ bandBudget n / x.r := by
  have hp := x.hr
  have hb := bandBudget_nn n
  by_cases hx : sep x.side i j x.pos ∈ Set.Icc (ε/2) R
  · have hs : 0 < 3*x.r := by positivity
    have hu : 3*x.r < x.side/2 := by linarith [hc.inside,hx.2,hc.side]
    have hf := ring_local.scaled hc.side hs hu i j
    have hm := hc.smooth_mask i j
    rw [(x.weights_congr (hc.band_patch hx hr) n).1,(x.weights_scale (hm.mul hf) _ n).1,
      Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
    refine le_trans ?_ (div_le_div_of_nonneg_left hb hp (by linarith : x.r ≤ 3*x.r))
    refine div_le_div_of_nonneg_right ((x.size_mul hm hf n).trans ?_) hs.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul (x.band_mask_size hc hr n)
      (x.size_shape ring_local hs hu ((div_le_iff₀ hs).mpr (by linarith)) i j n)
      (x.size_nn _ _) ((x.size_nn _ _).trans (x.band_mask_size hc hr n))) (by positivity)
  rw [(x.weights_zero (hc.band_off hx) n).1]
  positivity

theorem band_mark (hc : CutBand x.side R ε) (i j : Fin N) (b : Axis N)
    (hi : b.1 ≠ i) (hj : b.1 ≠ j) (n : ℕ) :
    x.mark b n (bandGreen x.side R ε i j) = 0 := by
  by_cases hx : sep x.side i j x.pos ∈ Set.Icc (ε/2) R
  · have hs : 0 < 3*sep x.side i j x.pos := by linarith [hc.small,hx.1]
    have hu : 3*sep x.side i j x.pos < x.side/2 := by linarith [hc.inside,hx.2,hc.side]
    have hf := ring_local.scaled x.hl hs hu i j
    have hm := hc.smooth_mask i j
    have ht := hc.ordered.trans_lt hc.outer
    have hg := bump_local.scaled x.hl hc.small ht i j
    have ha := x.mark_add (bump_local.scaled x.hl hc.pos hc.outer i j) (hg.scale (-1)) b n
    rw [(x.weights_scale hg _ n).2,x.mark_shape bump_local hc.pos hc.outer i j b hi hj,
      x.mark_shape bump_local hc.small ht i j b hi hj,mul_zero,add_zero] at ha
    have hh : x.mark b n (bandMask x.side R ε i j) = 0 := le_antisymm ha (x.mark_nn _ _ _)
    have he := x.mark_mul hm hf b n
    rw [hh,x.mark_shape ring_local hs hu i j b hi hj,mul_zero,zero_mul,add_zero,mul_zero] at he
    rw [(x.weights_congr (hc.band_patch hx rfl) n).2,(x.weights_scale (hm.mul hf) _ n).2,
      le_antisymm he (x.mark_nn _ _ _),mul_zero]
  exact (x.weights_zero (hc.band_off hx) n).2 b

end ScalePoint

end CoulombBEC
