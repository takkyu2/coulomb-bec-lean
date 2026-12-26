module

public import CoulombBEC.SmallReference

/-!
# The averaged exponential remainder tends to zero uniformly over all admissible boxes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

namespace Frame

variable {n m k : ℕ} [NeZero n] {g : Gate} {b : Box} (P : Frame n m k)
    (U : g.Grid b n) (L : Lane n m)

def damped (k : ℕ) := √(initialError k) * √(momentCap/(charge/4))

theorem damped_nn (k : ℕ) : 0 ≤ damped k := by unfold damped; positivity
theorem damped_zero : Tendsto damped atTop (𝓝 0) := by
  unfold damped
  simpa using initialError_zero.sqrt.mul_const (√(momentCap/(charge/4)))

theorem attenuate {x y : ℝ} (hx : 0 ≤ x) (hy : 4*y ≤ charge/4*x) :
    (√x * exp (2*y))^2 ≤ exp (charge/2*x)/(charge/4) := by
  rw [mul_pow,sq_sqrt hx,sq,← exp_add,le_div_iff₀ (by have := charge_pos; positivity)]
  calc
    _ = (charge/4*x) * exp (2*y+2*y) := by ring
    _ ≤ exp (charge/4*x) * exp (2*y+2*y) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (charge/4*x)]) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith only [hy]

theorem mean_amp {τ : ℝ} (hd : 16*g.growth τ/charge ≤ b.density) :
    (𝔼 p, (P.beside U L p).amplifier τ) ≤ damped k := by
  let C := P.beside U L
  let v := fun p ↦ √((C p).reference)
  let w := fun p ↦ v p * exp (2 * (C p).sizeExpense τ)
  have he (p) : (C p).amplifier τ = v p * w p := by
    unfold Corridor.amplifier w v
    rw [← mul_assoc,mul_self_sqrt (C p).reference_pos.le]
  have hv : rms v ≤ √(initialError k) := by
    apply sqrt_le_sqrt
    simp only [v,sq_sqrt (Corridor.reference_pos _).le]
    exact P.mean_reference U L
  have hw : rms w ≤ √(momentCap/(charge/4)) := by
    apply sqrt_le_sqrt
    apply le_trans _ (div_le_div_of_nonneg_right (P.exp_reference U L) (by
      have := charge_pos; positivity : 0 ≤ charge/4))
    rw [div_eq_mul_inv,expect_mul]
    apply expect_le_expect
    intro p _
    rw [← div_eq_mul_inv]
    apply attenuate (C p).reference_pos.le
    rw [Corridor.sizeExpense,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (C p).reference_pos.le
    rw [← mul_div_assoc,div_le_iff₀ b.density_pos]
    linarith only [(div_le_iff₀ charge_pos).mp hd]
  change (𝔼 p, (C p).amplifier τ) ≤ _
  simp_rw [he]
  exact (le_abs_self _).trans ((rms_cs v w).trans
    (mul_le_mul hv hw (rms_nn _) (sqrt_nonneg _)))

end Frame

end Sway

end CoulombBEC
