module

public import CoulombBEC.SpaceTests

/-!
# The Fourier multiplier of the radial Laplacian off the charge
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

def radTransform (f : ℝ → ℝ) (k : Space) :=
  ∫ x : Space, cos (inner ℝ x k) * radQuot f ‖x‖

variable {f : ℝ → ℝ}

theorem AwayJet.cosine_ibp (hf : AwayJet f) (i : Three) (k : Space) :
    (∫ x : Space, cos (inner ℝ x k) * radSecond f i x) =
      -(k i)^2 * radTransform f k := by
  have h1 := CompactTest.ibp (hf.first_test i) (hf.second_test i)
    (v := fun x ↦ cos (inner ℝ x k)) (V := fun x ↦ -sin (inner ℝ x k) * k i)
    (by fun_prop) (by fun_prop) (hf.hessian i) (cosine_line k i)
  have h2 := CompactTest.ibp hf.over.test (hf.first_test i)
    (v := fun x ↦ sin (inner ℝ x k)) (V := fun x ↦ cos (inner ℝ x k) * k i)
    (by fun_prop) (by fun_prop) (hf.gradient i) (sine_line k i)
  simp only [neg_mul,mul_right_comm _ (k i) _,integral_mul_const,integral_neg] at h1 h2
  rw [h1,h2,radTransform]
  ring

theorem AwayJet.transform (hf : AwayJet f) (k : Space) :
    radTransform (deriv (deriv f)) k = -‖k‖^2 * radTransform f k := by
  unfold radTransform at *
  simp_rw [← hf.laplacian,mul_sum]
  rw [integral_finsetSum]
  · change ∑ i, (∫ x : Space, cos (inner ℝ x k) * radSecond f i x) =
      -‖k‖^2 * radTransform f k
    simp_rw [hf.cosine_ibp]
    rw [← sum_mul,sum_neg_distrib,coord_sum_sq]
  · exact fun i _ ↦ (hf.second_test i).pair (by fun_prop)

def evenProfile : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n+1, f => deriv (deriv (evenProfile n f))

theorem AwayJet.even (hf : AwayJet f) (n : ℕ) : AwayJet (evenProfile n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.next.next

theorem AwayJet.iterate (hf : AwayJet f) (n : ℕ) (k : Space) :
    radTransform (evenProfile n f) k = (-‖k‖^2)^n * radTransform f k := by
  induction n with
  | zero => simp [evenProfile]
  | succ n ih =>
    rw [evenProfile,(hf.even n).transform,ih,pow_succ]
    ring

end CoulombBEC
