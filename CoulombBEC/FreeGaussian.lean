module

public import CoulombBEC.HeatCharacter
public import CoulombBEC.Gaussian

/-!
# Euclidean heat law, constants and complex Fourier transform
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real GaussianFourier
variable {s : ℝ}

def euclidHeat (s : ℝ) (x : Space) := exp (-(4*s)⁻¹ * ‖x‖^2)
def heatMass (s : ℝ) := (√(4*π))^3 * (√s)^3

theorem euclidHeat_pos (s : ℝ) (x : Space) : 0 < euclidHeat s x := exp_pos _
theorem heatMass_pos (hs : 0 < s) : 0 < heatMass s := by unfold heatMass; positivity

theorem euclidHeat_mass (hs : 0 < s) : ∫ x, euclidHeat s x = heatMass s := by
  unfold euclidHeat
  rw [integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [Space,finrank_euclideanSpace, Fintype.card_fin]
  rw [div_inv_eq_mul,show π * (4*s) = 4*π*s by ring,heatMass,← mul_pow,
    ← Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  norm_num

theorem euclidHeat_int (hs : 0 < s) : Integrable (euclidHeat s) volume := by
  by_contra hn
  exact (heatMass_pos hs).ne' ((euclidHeat_mass hs).symm.trans (integral_undef hn))

theorem euclidHeat_fourier (ℓ : ℝ) (hs : 0 < s) (p : Wave) :
    (∫ x, (euclidHeat s x:ℂ) * waveFn p (shiftBy ℓ x)) =
      (heatMass s:ℂ) * (heat ℓ s p:ℂ) := by
  let b : ℂ := ((4*s)⁻¹:ℝ)
  have hb : 0 < b.re := by change 0 < ((4*s)⁻¹:ℝ); positivity
  have hu : (heatMass s:ℂ) = (π / b) ^ (Module.finrank ℝ Space / 2 : ℂ) := by
    rw [← euclidHeat_mass hs,← integral_complex_ofReal,
      ← integral_cexp_neg_mul_sq_norm (V:=Space) hb]
    simp [euclidHeat,b]
  simp_rw [euclidHeat,shiftBy_phase,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_pow,← Complex.exp_add]
  simp_rw [real_inner_comm (point (mesh ℓ) p) _,mul_comm _ Complex.I]
  rw [integral_cexp_neg_mul_sq_norm_add hb,hu,Complex.I_sq,heat,energy,radius,
    Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
  congr 2
  dsimp [b]
  push_cast
  rw [div_mul_eq_div_div,div_inv_eq_mul]
  ring

end CoulombBEC
