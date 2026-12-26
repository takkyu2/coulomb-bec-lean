module

public import CoulombBEC.TransferCap
public import CoulombBEC.LocalMotionCap

/-!
# Absorbing all close pair costs before paying for the total moved mass
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

def drawTax (C B c L u : ℝ) :=
  3*B*allocationRate (2*B) L + c*moveFactor L + C*(moveFactor L+1) + C/u

theorem absorb_price {e C B c L u γ δ F W T d V N Z E R R₀ : ℝ}
    (hd : 1 ≤ d) (hN : V * d = N) (hF : 0 ≤ F) (hW : 0 ≤ W)
    (hu : 0 < u) (hc : 0 ≤ C) (he : e ≤ d*C)
    (ht : u*T ≤ F + δ/d*W)
    (hs : 4 * allocationRate (2*B) L * δ * C + 2*C*(δ/u) ≤ γ*moveFactor L)
    (hp : E ≤ allocationRate (2*B) L * (3*B*F + δ/d*C*W))
    (hr : R ≤ R₀ + 2*(e*moveFactor L)*F - γ*moveFactor L*W +
        2*(-N * Z + d*C*T + (2*C + d*C*moveFactor L)*F)) :
    E + (c*moveFactor L*F + (4*d)⁻¹ * R) ≤
      (4*d)⁻¹ * R₀ - (V/2*Z - drawTax C B c L u * F) := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have h0 := mul_nonneg (moveFactor_pos L).le hF
  have h1 := mul_le_mul_of_nonneg_right he h0
  have h2 := mul_le_mul_of_nonneg_right hs hW
  have h3 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*d*C/u by positivity)
  have h4 := mul_le_mul_of_nonneg_right hd (mul_nonneg hc hF)
  have h5 := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*d by positivity)
  have h6 : 0 ≤ d*C*F/u := by positivity
  apply (mul_le_mul_iff_right₀ (show 0 < 4*d by positivity)).mp
  rw [mul_add,mul_add,mul_inv_cancel_left₀ (show 4*d ≠ 0 by positivity),
    mul_sub,mul_inv_cancel_left₀ (show 4*d ≠ 0 by positivity)]
  rw [← hN] at hr
  unfold drawTax
  have h3' : 2*d*C*T ≤ 2*d*C/u * F + 2*C*(δ/u)*W := by
    convert h3 using 1 <;> field_simp
  have h5' : 4*d*E ≤ 4*d*allocationRate (2*B) L * (3*B*F) +
      4 * allocationRate (2*B) L * δ * C * W := by
    refine h5.trans (le_of_eq ?_)
    field_simp
  simp only [div_eq_mul_inv] at h2 h3' h6 ⊢
  linarith only [h1,h2,h3',h4,h5',h6,hr]

end CoulombBEC
