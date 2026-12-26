module

public import CoulombBEC.RadialJet

/-!
# First and second spatial derivatives of compact radial profiles
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

def axisUnit (i : Three) : Space := EuclideanSpace.single i 1

theorem axis_inner (i : Three) (x : Space) : inner ℝ x (axisUnit i) = x i := by
  rw [axisUnit,EuclideanSpace.inner_single_right]
  simp

theorem axis_coord (i : Three) (x : Space) :
    HasDerivAt (fun s : ℝ ↦ (x + s • axisUnit i) i) 1 0 := by
  simpa [axisUnit] using (hasDerivAt_id' (0:ℝ)).const_add (x i)

theorem axis_norm (i : Three) {x : Space} (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖x + s • axisUnit i‖) (x i / ‖x‖) 0 := by
  have ht := (((hasDerivAt_id' (0:ℝ)).smul_const (axisUnit i)).const_add x).norm_sq
  have h := ht.sqrt (by simp [hx])
  simp only [sqrt_sq (norm_nonneg _),zero_smul,add_zero,one_smul,axis_inner] at h
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

variable {f : ℝ → ℝ}

theorem AwayJet.line (hf : AwayJet f) (i : Three) (x : Space) :
    HasDerivAt (fun s : ℝ ↦ f ‖x + s • axisUnit i‖)
      (radQuot (deriv f) ‖x‖ * x i) 0 := by
  by_cases hx : x = 0
  · subst x
    simp only [norm_zero,radQuot,div_zero,zero_mul]
    refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
    have ht : Tendsto (fun s : ℝ ↦ ‖(0:Space) + s • axisUnit i‖) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun s : ℝ ↦ ‖(0:Space) + s • axisUnit i‖) by fun_prop).tendsto 0
    exact hf.small.comp_tendsto ht
  have hd := (hf.diff ‖x + (0:ℝ) • axisUnit i‖).comp 0 (axis_norm i hx)
  simp only [Function.comp_def,zero_smul,add_zero] at hd
  rw [show deriv f ‖x‖ * (x i / ‖x‖) = radQuot (deriv f) ‖x‖ * x i by
    unfold radQuot; ring] at hd
  exact hd

def radSecond (f : ℝ → ℝ) (i : Three) (x : Space) :=
  radFlux f ‖x‖ + radQuot (deriv (radFlux f)) ‖x‖ * (x i)^2

theorem AwayJet.gradient (hf : AwayJet f) (i : Three) (x : Space) :
    HasLineDerivAt ℝ (fun y ↦ radQuot f ‖y‖) (radFlux f ‖x‖ * x i) x (axisUnit i) :=
  hf.over.line i x

theorem AwayJet.hessian (hf : AwayJet f) (i : Three) (x : Space) :
    HasLineDerivAt ℝ (fun y ↦ radFlux f ‖y‖ * y i) (radSecond f i x) x (axisUnit i) := by
  have hd := (hf.flux.line i x).mul (axis_coord i x)
  simp only [zero_smul,add_zero,mul_one] at hd
  unfold HasLineDerivAt radSecond
  convert hd using 1
  ring

theorem coord_sum_sq (x : Space) : ∑ i : Three, (x i)^2 = ‖x‖^2 := by
  simp [EuclideanSpace.norm_sq_eq]

theorem AwayJet.laplacian (hf : AwayJet f) (x : Space) :
    ∑ i, radSecond f i x = radQuot (deriv (deriv f)) ‖x‖ := by
  unfold radSecond
  rw [sum_add_distrib,sum_const,← mul_sum,coord_sum_sq,← hf.flux_eq,
    hf.flux.next.mult ‖x‖]
  simp only [Three,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end CoulombBEC
