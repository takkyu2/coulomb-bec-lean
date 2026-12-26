module

public import CoulombBEC.PhysicalBand

/-!
# Smooth physical coordinates and their exact values near a collision
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ s R ε r : ℝ} {i j : Fin N} {X : Torus N}

def coordAt (ℓ s : ℝ) (i j : Fin N) (a : Three) := s • scaledShape ℓ s i j (coordShape a)

def pairCoord (ℓ : ℝ) (i j : Fin N) (a : Three) := coordAt ℓ (ℓ/4) i j a

theorem coordAt_smooth (hl : 0 < ℓ) (hs : 0 < s) (hu : s < ℓ/2)
    (i j : Fin N) (a : Three) : BoxSmooth ℓ (coordAt ℓ s i j a) :=
  ((coord_local a).scaled hl hs hu i j).scale _

theorem pairCoord_smooth (hl : 0 < ℓ) (i j : Fin N) (a : Three) :
    BoxSmooth ℓ (pairCoord ℓ i j a) := coordAt_smooth hl (by positivity) (by linarith) i j a

theorem coordAt_value (hl : 0 < ℓ) (hs : 0 < s) (hx : sep ℓ i j X ≤ s/2) (a : Three) :
    coordAt ℓ s i j a X = liftPair ℓ i j X a := by
  have he := bump_value hl hs i j X
  rw [cut_one hs (sep_nn hl _ _ _) hx] at he
  rw [coordAt,Pi.smul_apply,smul_eq_mul,scaledShape,coordShape,
    show bumpShape (s⁻¹ • liftPair ℓ i j X) = 1 from he,one_mul]
  simp [hs.ne']

theorem coordAt_local (hl : 0 < ℓ) (hs : 0 < s) (hx : sep ℓ i j X < s/2) (a : Three) :
    coordAt ℓ s i j a =ᶠ[𝓝 X] fun Y ↦ liftPair ℓ i j Y a := by
  have hc : Continuous (sep ℓ i j) := pair_radius_cont _ _ _
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with Y hy
  exact coordAt_value hl hs (le_of_lt hy) a

theorem pairCoord_local (hl : 0 < ℓ) (hx : sep ℓ i j X < ℓ/8) (a : Three) :
    pairCoord ℓ i j a =ᶠ[𝓝 X] fun Y ↦ liftPair ℓ i j Y a :=
  coordAt_local hl (by positivity : 0 < ℓ/4) (by linarith) a

def coordinateBudget (n : ℕ) := 3 * ∑ a : Three, shapeCost 1 n (coordShape a)

theorem coordinateBudget_nn (n : ℕ) : 0 ≤ coordinateBudget n :=
  mul_nonneg (by norm_num) (sum_nonneg fun a _ ↦ shapeCost_nn (coord_local a) zero_le_one n)

namespace ScalePoint
variable (x : ScalePoint N)

theorem coord_size (hr : x.r = sep x.side i j x.pos) (hx : x.r < x.side/8)
    (a : Three) (n : ℕ) :
    x.size n (pairCoord x.side i j a) ≤ coordinateBudget n * x.r := by
  have hp := x.hr
  have hs : 0 < 3*x.r := by positivity
  have hu : 3*x.r < x.side/2 := by linarith
  have he := (pairCoord_local x.hl (i := i) (j := j) (X := x.pos) (by linarith) a).trans
    (coordAt_local x.hl hs (by linarith) a).symm
  have hf := (coord_local a).scaled x.hl hs hu i j
  rw [(x.weights_congr he n).1,coordAt,(x.weights_scale hf _ n).1,Real.norm_of_nonneg hs.le]
  have hm := x.size_shape (coord_local a) hs hu
    (by rw [div_le_iff₀ hs]; linarith : x.r/(3*x.r) ≤ 1) i j n
  refine (mul_le_mul_of_nonneg_left (hm.trans (single_le_sum
    (f := fun a ↦ shapeCost 1 n (coordShape a))
      (fun a _ ↦ shapeCost_nn (coord_local a) zero_le_one n) (mem_univ a))) hs.le).trans_eq ?_
  unfold coordinateBudget
  ring

theorem coord_mark (i j : Fin N) (a : Three) (b : Axis N) (hi : b.1 ≠ i) (hj : b.1 ≠ j)
    (n : ℕ) : x.mark b n (pairCoord x.side i j a) = 0 := by
  have hl := x.hl
  have hs : 0 < x.side/4 := by positivity
  have hu : x.side/4 < x.side/2 := by linarith
  have hf := (coord_local a).scaled hl hs hu i j
  rw [pairCoord,coordAt,(x.weights_scale hf _ n).2,x.mark_shape (coord_local a) hs hu i j b hi hj,
    mul_zero]

end ScalePoint

end CoulombBEC
