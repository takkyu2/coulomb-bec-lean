module

public import CoulombBEC.CellCount

/-!
# Uniform cubical grids and the exact absence of aliasing on the offset frequencies
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {m : ℕ} {ℓ : ℝ}

def gridCenter {m : ℕ} (x : CubeIndex m) : Site :=
  fun i ↦ (((x i).val / (m:ℝ) : ℝ) : UnitAddCircle)

theorem grid_axis (hm : 0 < m) (k : ℤ) (hk : k ≠ 0) (hki : |k| < (m:ℤ)) :
    ∑ r : Fin m, fourier k ((r.val/(m:ℝ) : ℝ) : UnitAddCircle) = 0 := by
  let a := 2 * π * k / m
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hstep : ∀ j : ℤ, a ≠ j * (2 * π) := by
    intro j hj
    unfold a at hj
    rw [div_eq_iff hm'] at hj
    have he : (k : ℝ) = (m : ℝ) * j := by
      apply mul_right_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
      exact (by rw [show (k : ℝ) * (2*π) = 2*π*k by ring,hj];ring)
    exact hk (Int.eq_zero_of_abs_lt_dvd ⟨j, by exact_mod_cast he⟩ hki)
  have hsin : sin (m * a / 2) = 0 := by
    rw [show m * a / 2 = k * π by unfold a; field_simp,sin_int_mul_pi]
  have he (r : Fin m) : fourier k ((r.val/(m:ℝ) : ℝ) : UnitAddCircle) =
      Complex.exp (((a * r.val + 0:ℝ):ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    unfold a
    push_cast
    ring
  simp only [he]
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.exp_ofReal_mul_I_re,Complex.zero_re]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ cos (a * i + 0)),Real.sum_cos m hstep 0,hsin]
    simp
  · simp only [Complex.im_sum,Complex.exp_ofReal_mul_I_im,Complex.zero_im]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ sin (a * i + 0)),Real.sum_sin m hstep 0,hsin]
    simp

theorem grid_cancel (hm : ⌈ℓ⌉₊ ≤ m) (p : Wave) (hp : p ∈ cellSet ℓ) (h : p ≠ 0) :
    ∑ x : CubeIndex m, waveFn p (gridCenter x) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp h
  have he : |p i| < (m:ℤ) := by
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hp
    simp only [Pi.sub_apply,cubeWave]
    have h1 := (x i).isLt
    have h2 := (y i).isLt
    rw [abs_lt]
    omega
  let f (a : Fin 3) (r : Fin m) := fourier (p a) ((r.val/(m:ℝ) : ℝ) : UnitAddCircle)
  change ∑ x : CubeIndex m, ∏ j, f j (x j) = 0
  rw [← Fintype.prod_sum f]
  exact prod_eq_zero (mem_univ i) (grid_axis (by have := abs_nonneg (p i); omega) _ hi he)

theorem grid_card (m : ℕ) : Fintype.card (CubeIndex m) = m^3 := by
  simp [CubeIndex]

end CoulombBEC
