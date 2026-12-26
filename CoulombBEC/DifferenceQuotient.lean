module

public import CoulombBEC.FourierShift

/-!
# Finite differences and the exact kinetic form on a periodic box
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {F : FieldFn N}

def displacement (ℓ t : ℝ) (i : Axis N) : Torus N := Pi.single i ((t / ℓ : ℝ) : UnitAddCircle)

theorem free_components (ℓ : ℝ) (k : Config N) :
    free ℓ k = ∑ i, component ℓ k i ^ 2 := by
  simp only [free,energy_components,component,Fintype.sum_prod_type]

theorem displacement_phase (ℓ t : ℝ) (k : Config N) (i : Axis N) :
    character k (displacement ℓ t i) =
      Complex.exp (Complex.I * ((component ℓ k i * t : ℝ) : ℂ)) := by
  rw [character_formula,prod_eq_single i]
  · rw [displacement, Pi.single_eq_same, fourier_coe_apply, component,mesh]
    push_cast
    congr 1
    ring
  · intro j _ hj
    simp [displacement, Pi.single_eq_of_ne hj]
  simp

def chord (a t : ℝ) := (2 * sin (a * t / 2) / t) ^ 2

theorem displacement_chord (ℓ t : ℝ) (k : Config N) (i : Axis N) :
    ‖character k (displacement ℓ t i) - 1‖ ^ 2 / t ^ 2 =
      chord (component ℓ k i) t := by
  rw [displacement_phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs,
    chord, div_pow]

theorem chord_le (a t : ℝ) : chord a t ≤ a ^ 2 := by
  by_cases ht : t = 0
  · simp [ht,chord,sq_nonneg]
  rw [chord, div_pow, div_le_iff₀ (sq_pos_of_ne_zero ht), ← mul_pow]
  have hx : |sin (a*t/2)| ≤ |a*t/2| := Real.abs_sin_le_abs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
  apply sq_le_sq.mpr
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem chord_limit (a : ℝ) : Tendsto (chord a) (𝓝[≠] 0) (𝓝 (a ^ 2)) := by
  have h : HasDerivAt (fun t : ℝ ↦ 2 * sin (a*t/2)) a 0 := by
    convert (((hasDerivAt_id' (0:ℝ)).const_mul a).div_const 2).sin.const_mul 2 using 1
    simp
    ring
  unfold chord
  simpa only [zero_add, mul_zero, zero_div, sin_zero, sub_zero, smul_eq_mul,
    inv_mul_eq_div] using (hasDerivAt_iff_tendsto_slope_zero.mp h).pow 2

def diffCostAt (ℓ t : ℝ) (k : Config N) := ∑ i, chord (component ℓ k i) t

theorem diffCostAt_nn (ℓ t : ℝ) (k : Config N) : 0 ≤ diffCostAt ℓ t k :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem diffCostAt_le (ℓ t : ℝ) (k : Config N) : diffCostAt ℓ t k ≤ free ℓ k := by
  rw [free_components]
  exact sum_le_sum fun _ _ ↦ chord_le _ _

theorem diffCostAt_limit (ℓ : ℝ) (k : Config N) :
    Tendsto (fun t ↦ diffCostAt ℓ t k) (𝓝[≠] 0) (𝓝 (free ℓ k)) := by
  rw [free_components]
  exact tendsto_finsetSum _ (fun i _ ↦ chord_limit _)

def diffEnergy (ℓ t : ℝ) (F : FieldFn N) :=
  ∑ i : Axis N, normSq (fun x ↦ F (x + displacement ℓ t i) - F x) / t ^ 2

theorem diffEnergy_sum (ℓ t : ℝ) (hF : MemLp F 2 volume) :
    HasSum (fun k ↦ diffCostAt ℓ t k * ‖fc F k‖ ^ 2) (diffEnergy ℓ t F) := by
  have hh (i : Axis N) (_ : i ∈ univ) :
      HasSum (fun k ↦ chord (component ℓ k i) t * ‖fc F k‖ ^ 2)
        (normSq (fun x ↦ F (x + displacement ℓ t i) - F x) / t ^ 2) := by
    convert (fourier_mass ((translate_norm hF (displacement ℓ t i)).sub hF)).div_const
      (t ^ 2) using 1
    ext k
    rw [show ((fun x ↦ F (x + displacement ℓ t i)) - F) =
      (fun x ↦ F (x + displacement ℓ t i) - F x) from rfl, fc_difference hF, norm_mul, mul_pow, ← displacement_chord, div_mul_eq_mul_div]
  simp only [diffCostAt, sum_mul]
  exact hasSum_sum hh

end CoulombBEC
