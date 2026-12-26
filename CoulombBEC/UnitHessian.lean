module

public import CoulombBEC.SmoothBonds

/-!
# Similarity of the smooth Hessian under simultaneous scaling of the box and the core
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R : ℝ} {i j : Fin N} {u : Wave → ℝ}

theorem smooth_factor_unit (hl : 0 < ℓ) (q : Wave) :
    smoothFactor ℓ (ℓ/8) q = smoothFactor 1 (1/8) q := by
  have he : (ℓ/8) • point (mesh ℓ) q = ((1:ℝ)/8) • point (mesh 1) q := by
    ext i
    simp [mesh]
    field_simp
  unfold smoothFactor coreTail cutProfile
  rw [unitCore_flat.1.stretch_laplace (by positivity : 0 < ℓ/8),
    unitCore_flat.1.stretch_laplace (by norm_num : 0 < (1:ℝ)/8),he]

theorem radius_unit (hl : 0 < ℓ) (q : Wave) : radius ℓ q = radius 1 q / ℓ := by
  simpa using radius_scale hl 1 q

theorem hessian_symbol_unit (hl : 0 < ℓ) (c a : Three) (q : Wave) :
    diffSymbol ℓ a (diffSymbol ℓ c (farSymbol ℓ (ℓ/8))) q =
      1/ℓ^3 * diffSymbol 1 a (diffSymbol 1 c (farSymbol 1 (1/8))) q := by
  unfold diffSymbol waveCoord farSymbol longSymbol green energy
  rw [smooth_factor_unit hl,radius_unit hl]
  unfold mesh
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_pow,inv_pow,inv_one]
  field_simp

theorem farHessian_unit (hl : 0 < ℓ) (c a : Three) (z : Site) :
    farHessian ℓ (ℓ/8) c a z = (↑(1/ℓ^3:ℝ):ℂ) * farHessian 1 (1/8) c a z := by
  unfold farHessian siteSeries
  simp only [hessian_symbol_unit hl,Complex.ofReal_mul,mul_assoc]
  exact tsum_mul_left

end CoulombBEC
