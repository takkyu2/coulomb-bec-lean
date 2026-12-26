module

public import CoulombBEC.FlatMetric
public import CoulombBEC.WeightRadius

/-!
# The flattened distance has uniform derivative bounds at the separation scale
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

def flatBudget (n : ℕ) := 16 * (1 + shapeCost 4 n flatShape)

theorem flatBudget_nn (n : ℕ) : 0 ≤ flatBudget n := by
  have := shapeCost_nn flat_local (show (0:ℝ) ≤ 4 by norm_num) n
  unfold flatBudget
  positivity

variable {N : ℕ}

namespace ScalePoint
variable (x : ScalePoint N) {i j : Fin N} {s : ℝ}

theorem flat_cost (hs : 0 < s) (hu : s < x.side/2)
    (hm : x.r/s ≤ 4) (hw : s ≤ 4*x.r) (i j : Fin N) (n : ℕ) :
    x.size n (flatAt x.side s i j) ≤ flatBudget n * x.r^2 := by
  have hj := flat_local.scaled x.hl hs hu i j
  have hc : BoxSmooth x.side (fun _ : Torus N ↦ (1:ℝ)) := BoxSmooth.const _ _
  rw [flatAt,(x.weights_scale (hc.add hj) _ n).1,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (x.size_add hc hj n) (sq_nonneg _)).trans ?_
  rw [(x.weights_const n (1:ℝ)).1,norm_one]
  have hn := x.size_nn n (scaledShape x.side s i j flatShape)
  refine (mul_le_mul (pow_le_pow_left₀ hs.le hw 2)
    (add_le_add le_rfl (x.size_shape flat_local hs hu hm i j n)) (by positivity)
      (sq_nonneg _)).trans_eq ?_
  unfold flatBudget
  ring

theorem flat_size (hx : x.r = sep x.side i j x.pos) (n : ℕ) :
    x.size n (flatSq x.side i j) ≤ flatBudget n * x.r^2 := by
  have hl := x.hl
  have hr := x.hr
  by_cases h : x.r < x.side/16
  · have he := (flat_near x.hl (by positivity : 0 < x.side/4) (X := x.pos)
      (i := i) (j := j) (by linarith)).trans (flat_near x.hl
        (by positivity : 0 < 4*x.r) (X := x.pos) (i := i) (j := j) (by linarith)).symm
    rw [flatSq,(x.weights_congr he n).1]
    exact x.flat_cost (by positivity) (by linarith) ((div_le_iff₀ (by positivity)).mpr
      (by linarith)) le_rfl i j n
  exact x.flat_cost (by positivity : 0 < x.side/4) (by linarith)
    ((div_le_iff₀ (by positivity)).mpr (by linarith [sep_le hl i j x.pos])) (by linarith) i j n

theorem flat_mark_zero (i j : Fin N) (b : Axis N) (hi : b.1 ≠ i) (hj : b.1 ≠ j) (n : ℕ) :
    x.mark b n (flatSq x.side i j) = 0 := by
  have hl := x.hl
  have hs : 0 < x.side/4 := by positivity
  have hu : x.side/4 < x.side/2 := by linarith
  have hm := flat_local.scaled hl hs hu i j
  have hc : BoxSmooth x.side (fun _ : Torus N ↦ (1:ℝ)) := BoxSmooth.const _ _
  rw [flatSq,flatAt,(x.weights_scale (hc.add hm) _ n).2]
  have he := x.mark_add hc hm b n
  rw [(x.weights_const n (1:ℝ)).2,x.mark_shape flat_local hs hu i j b hi hj,zero_add] at he
  rw [le_antisymm he (x.mark_nn _ _ _),mul_zero]

end ScalePoint

end CoulombBEC
